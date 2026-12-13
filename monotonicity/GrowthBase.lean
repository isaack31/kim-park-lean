import Conjectures.KPContour

/-! The truncated beta weight in the original contour coordinate.
A lower bound on its mass also controls both endpoint errors. -/
noncomputable section
namespace KimPark.Increment
open Real MeasureTheory Set KimPark.Sharp
set_option maxHeartbeats 1300000

def u (x : ℝ) : ℝ := x/(1+x)
def weight (n : ℕ) (x : ℝ) : ℝ := √x/(1+x)^(n+1)
def area (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..0.018, f x

private theorem growth_base : (20000:ℝ)*2300^4 < (1.018:ℝ)^2300 := by
  have h : (20000:ℚ)*2300^4 < (1018/1000:ℚ)^2300 := by decide +kernel
  have t := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at t
  rw [show (1.018:ℝ) = 1018/1000 by norm_num]
  exact t

theorem outer_growth {n : ℕ} (hn : 2300 ≤ n) :
    20000*(n:ℝ)^4 < (1.018:ℝ)^n := by
  induction n, hn using Nat.le_induction with
  | base => exact_mod_cast growth_base
  | succ n hn ih =>
    have h : (2300:ℝ) ≤ n := by exact_mod_cast hn
    have d : ((n:ℝ)+1)^4 ≤ (n:ℝ)^4 * 1.018 := by
      have l : (n:ℝ)+1 ≤ n*1.001 := by linarith
      refine (pow_le_pow_left₀ (by positivity) l 4).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    rw [pow_succ (1.018:ℝ), Nat.cast_succ]
    linarith

theorem weight_cont (n : ℕ) : ContinuousOn (weight n) (Icc 0 0.018) :=
  contDensity n (continuous_sqrt.continuousOn)

theorem mass_lower {n : ℕ} (hn : 2300 ≤ n) : 4/(n:ℝ)^2 ≤ area (weight n) := by
  have h : (2300:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have lo : 0 < 1/(n:ℝ) := by positivity
  have mid : 1/(n:ℝ) ≤ 2/n := div_le_div_of_nonneg_right (by norm_num) p.le
  have hi' : 2/(n:ℝ) ≤ 0.018 := (div_le_iff₀ p).mpr (by linarith)
  have hi : IntervalIntegrable (weight n) volume 0 0.018 :=
    (weight_cont n).intervalIntegrable_of_Icc (by norm_num)
  have nonneg (δ : ℝ) (hd : δ ∈ Ioc (0:ℝ) 0.018) : 0 ≤ weight n δ := by
    have hδ := hd.1
    unfold weight
    positivity
  have sub := intervalIntegral.integral_mono_interval lo.le mid hi'
    (ae_restrict_of_forall_mem measurableSet_Ioc nonneg) hi
  refine le_trans ?_ sub
  have subint : IntervalIntegrable (weight n) volume (1/n) (2/n) :=
    hi.mono_set (by rw [uIcc_of_le mid, uIcc_of_le (by norm_num : (0:ℝ) ≤ 0.018)]
                    exact Icc_subset_Icc lo.le hi')
  have lower (δ : ℝ) (d : δ ∈ Icc (1/(n:ℝ)) (2/n)) : (4:ℝ)/n ≤ weight n δ := by
    have pd := lo.trans_le d.1
    have root : 40/(n:ℝ) ≤ √δ := by
      have q : (40/(n:ℝ))^2 ≤ 1/n := by field_simp; linarith
      nlinarith [Real.sq_sqrt pd.le, Real.sqrt_nonneg δ, d.1]
    apply (le_div_iff₀ (by positivity : 0 < (1+δ)^(n+1))).mpr
    refine (mul_le_mul_of_nonneg_left
      (denominator_bound (n := n) (by omega) pd.le d.2) (by positivity)).trans ?_
    convert root using 1
    ring
  have step := intervalIntegral.integral_mono_on mid (intervalIntegrable_const (c := (4:ℝ)/n)) subint lower
  rw [intervalIntegral.integral_const, smul_eq_mul] at step
  convert step using 1
  ring

end KimPark.Increment
