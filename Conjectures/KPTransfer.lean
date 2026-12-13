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

/-- On the segment [1/n, 2/n], the denominator is at most 10.
Both transfer arguments use this same lower estimate. -/
theorem segment_lower {n : ℕ} (hn : 1450 ≤ n) {J : ℝ → ℝ} {a : ℝ}
    (hi : IntervalIntegrable (density J n) volume 0 0.018) (ha : 0 ≤ a)
    (hj : ∀ δ ∈ Ioc (0:ℝ) 0.018, 0 ≤ J δ)
    (bound : ∀ δ ∈ Ioc (0:ℝ) 0.018, 1/(n:ℝ) ≤ δ → a*10 ≤ J δ) :
    a/(n:ℝ) ≤ ∫ δ in (0:ℝ)..0.018, density J n δ := by
  have h : (1450:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have lo : 0 < 1/(n:ℝ) := by positivity
  have mid : 1/(n:ℝ) ≤ 2/n := div_le_div_of_nonneg_right (by norm_num) p.le
  have hi' : 2/(n:ℝ) ≤ 0.018 := (div_le_iff₀ p).mpr (by linarith)
  have nonneg (δ : ℝ) (hd : δ ∈ Ioc (0:ℝ) 0.018) : 0 ≤ density J n δ := by
    have := hd.1
    exact div_nonneg (hj δ hd) (by positivity)
  refine le_trans ?_ (intervalIntegral.integral_mono_interval lo.le mid hi'
    (ae_restrict_of_forall_mem measurableSet_Ioc nonneg) hi)
  have subint : IntervalIntegrable (density J n) volume (1/n) (2/n) :=
    hi.mono_set (by rw [uIcc_of_le mid, uIcc_of_le (by norm_num : (0:ℝ) ≤ 0.018)]
                    exact Icc_subset_Icc lo.le hi')
  have lower (δ : ℝ) (d : δ ∈ Icc (1/(n:ℝ)) (2/n)) : a ≤ density J n δ := by
    have pd := lo.trans_le d.1
    exact (le_div_iff₀ (by positivity : 0 < (1+δ)^(n+1))).mpr
      ((mul_le_mul_of_nonneg_left (denominator_bound hn pd.le d.2) ha).trans
        (bound δ ⟨pd,d.2.trans hi'⟩ d.1))
  have step := intervalIntegral.integral_mono_on mid (intervalIntegrable_const (c := a)) subint lower
  rw [intervalIntegral.integral_const, smul_eq_mul] at step
  convert step using 1
  ring

theorem integral_lower {J : ℝ → ℝ} {n : ℕ} (hn : 1450 ≤ n)
    (hj : ∀ δ ∈ Ioc (0:ℝ) 0.018, 0.15*δ*√δ ≤ J δ)
    (hi : IntervalIntegrable (density J n) volume 0 0.018) :
    (0.57:ℝ) / (n:ℝ)^3 ≤ ∫ δ in (0:ℝ)..0.018, density J n δ := by
  have h : (1450:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  rw [show (0.57:ℝ)/n^3 = 0.57/n^2/n by ring]
  refine segment_lower hn hi (by positivity) ?_ ?_
  · intro δ hd
    have := hd.1
    exact le_trans (by positivity) (hj δ hd)
  intro δ hd hδ
  have root : 38/(n:ℝ) ≤ √δ := by
    apply Real.le_sqrt_of_sq_le
    exact le_trans (by field_simp; linarith) hδ
  rw [show (0.57:ℝ)/n^2*10 = 0.15*(1/n)*(38/n) by ring]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hδ (by norm_num)) root
    (by positivity) (by have := hd.1; positivity)).trans (hj δ hd)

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
