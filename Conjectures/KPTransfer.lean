import Conjectures.KPJump
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Transfer from boundary values to coefficients. The integral inequality from
contour deformation is an explicit hypothesis, not a new axiom. -/
noncomputable section
namespace KimPark.Sharp
open MeasureTheory Real Set
set_option maxHeartbeats 1000000

private theorem outer_base : (3:ℝ)*1450^3 < 0.076 * (1.018:ℝ)^1450 := by
  have h : (3:ℚ)*1450^3 < (76/1000) * (1018/1000:ℚ)^1450 := by decide +kernel
  have t := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at t
  convert t using 1; norm_num

theorem outer_bound (n : ℕ) (hn : 1450 ≤ n) :
    (3:ℝ)*n^3 < 0.076 * (1.018:ℝ)^n := by
  induction n, hn using Nat.le_induction with
  | base => exact_mod_cast outer_base
  | succ n hn ih =>
    have h : (1450:ℝ) ≤ n := by exact_mod_cast hn
    have d : ((n:ℝ)+1)^3 ≤ (n:ℝ)^3 * 1.018 := by
      have l : (n:ℝ)+1 ≤ n*1.001 := by linarith
      refine (pow_le_pow_left₀ (by positivity) l 3).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    rw [pow_succ (1.018:ℝ), Nat.cast_succ]
    linarith

theorem denominator_bound {n : ℕ} (hn : 1450 ≤ n) {δ : ℝ} (hd : 0 ≤ δ)
    (hu : δ ≤ 2/n) : (1+δ)^(n+1) ≤ 10 := by
  have h : (1450:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have s := (le_div_iff₀ p).mp hu
  have t : δ ≤ 0.01 := by nlinarith
  rw [pow_succ]
  have e : (1+δ)^n ≤ exp 1 * exp 1 := by
    refine (pow_le_pow_left₀ (by positivity)
      (show 1+δ ≤ exp δ by linarith [add_one_le_exp δ]) n).trans ?_
    rw [← exp_nat_mul, ← exp_add]
    exact exp_le_exp.mpr (by linarith)
  refine (mul_le_mul e (show 1+δ ≤ 1.01 by linarith) (by positivity) (by positivity)).trans ?_
  have h3 : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
  nlinarith [exp_pos 1]

def density (J : ℝ → ℝ) (n : ℕ) (δ : ℝ) := J δ / (1+δ)^(n+1)

/-- A polynomial lower bound from just the segment [1/n, 2/n]. -/
theorem integral_lower {J : ℝ → ℝ} {n : ℕ} (hn : 1450 ≤ n)
    (hj : ∀ δ ∈ Ioc (0:ℝ) 0.018, 0.15*δ*√δ ≤ J δ)
    (hi : IntervalIntegrable (density J n) volume 0 0.018) :
    (0.57:ℝ) / (n:ℝ)^3 ≤ ∫ δ in (0:ℝ)..0.018, density J n δ := by
  have h : (1450:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have lo : 0 < 1/(n:ℝ) := by positivity
  have mid : 1/(n:ℝ) ≤ 2/n := div_le_div_of_nonneg_right (by norm_num) p.le
  have hi' : 2/(n:ℝ) ≤ 0.018 := (div_le_iff₀ p).mpr (by linarith)
  have nonneg (δ : ℝ) (hd : δ ∈ Ioc (0:ℝ) 0.018) : 0 ≤ density J n δ := by
    have hδ := hd.1
    exact div_nonneg ((show 0 ≤ 0.15*δ*√δ by positivity).trans (hj δ hd)) (by positivity)
  have sub := intervalIntegral.integral_mono_interval lo.le mid hi'
    (ae_restrict_of_forall_mem measurableSet_Ioc nonneg) hi
  refine le_trans ?_ sub
  have subint : IntervalIntegrable (density J n) volume (1/n) (2/n) :=
    hi.mono_set (by rw [uIcc_of_le mid, uIcc_of_le (by norm_num : (0:ℝ) ≤ 0.018)]
                    exact Icc_subset_Icc lo.le hi')
  have lower (δ : ℝ) (d : δ ∈ Icc (1/(n:ℝ)) (2/n)) :
      (0.57:ℝ)/n^2 ≤ density J n δ := by
    have pd := lo.trans_le d.1
    have root : 38/(n:ℝ) ≤ √δ := by
      have q : (38/(n:ℝ))^2 ≤ 1/n := by field_simp; linarith
      nlinarith [Real.sq_sqrt pd.le, Real.sqrt_nonneg δ, d.1]
    have j := hj δ ⟨pd,d.2.trans hi'⟩
    have x : (0.57:ℝ)/n^2*10 = 0.15*(1/n)*(38/n) := by ring
    apply (le_div_iff₀ (by positivity : 0 < (1+δ)^(n+1))).mpr
    refine (mul_le_mul_of_nonneg_left (denominator_bound hn pd.le d.2) (by positivity)).trans ?_
    rw [x]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left d.1 (by norm_num)) root
      (by positivity) (by positivity)).trans j
  have step := intervalIntegral.integral_mono_on mid (intervalIntegrable_const (c := (0.57:ℝ)/n^2)) subint lower
  rw [intervalIntegral.integral_const, smul_eq_mul] at step
  convert step using 1
  ring

theorem transfer {J : ℝ → ℝ} {n : ℕ} (hn : 1450 ≤ n) {g r : ℝ} (hr : 0 < r)
    (hj : ∀ δ ∈ Ioc (0:ℝ) 0.018, 0.15*δ*√δ ≤ J δ)
    (hi : IntervalIntegrable (density J n) volume 0 0.018)
    (contour : (∫ δ in (0:ℝ)..0.018, density J n δ)/π - 3/1.018^n ≤ r^n*g) :
    0 < g := by
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have pp := Real.pi_pos
  have e : 3/(1.018:ℝ)^n < 0.076/(n:ℝ)^3 :=
    (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (outer_bound n hn)
  have main := div_le_div₀ ((by positivity : (0:ℝ) ≤ 0.57/(n:ℝ)^3).trans
    (integral_lower hn hj hi)) (integral_lower hn hj hi) pp pi_lt_four.le
  have k : (0.076:ℝ)/(n:ℝ)^3 < 0.57/(n:ℝ)^3/4 := by field_simp; norm_num
  have pos := lt_of_lt_of_le (sub_pos.mpr ((e.trans k).trans_le main)) contour
  exact pos_of_mul_pos_right pos (by positivity)

end KimPark.Sharp
