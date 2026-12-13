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

private theorem growth_base : (4000:ℝ)*2200^4 < (1.018:ℝ)^2200 := by
  have h : (4000:ℚ)*2200^4 < (1018/1000:ℚ)^2200 := by decide +kernel
  have t := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at t
  rw [show (1.018:ℝ) = 1018/1000 by norm_num]
  exact t

theorem outer_growth {n : ℕ} (hn : 2200 ≤ n) :
    4000*(n:ℝ)^4 < (1.018:ℝ)^n := by
  induction n, hn using Nat.le_induction with
  | base => exact_mod_cast growth_base
  | succ n hn ih =>
    have h : (2200:ℝ) ≤ n := by exact_mod_cast hn
    have d : ((n:ℝ)+1)^4 ≤ (n:ℝ)^4 * 1.018 := by
      have l : (n:ℝ)+1 ≤ n*1.001 := by linarith
      refine (pow_le_pow_left₀ (by positivity) l 4).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    rw [pow_succ (1.018:ℝ), Nat.cast_succ]
    linarith

theorem weight_cont (n : ℕ) : ContinuousOn (weight n) (Icc 0 0.018) :=
  contDensity n (continuous_sqrt.continuousOn)

theorem mass_lower {n : ℕ} (hn : 2200 ≤ n) : 4/(n:ℝ)^2 ≤ area (weight n) := by
  have h : (2200:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have hi : IntervalIntegrable (density Real.sqrt n) volume 0 0.018 :=
    (weight_cont n).intervalIntegrable_of_Icc (by norm_num)
  rw [show (4:ℝ)/n^2 = 4/n/n by ring]
  refine segment_lower (by omega) hi (by positivity) (fun _ _ => sqrt_nonneg _) ?_
  intro δ _ hδ
  apply Real.le_sqrt_of_sq_le
  exact le_trans (by field_simp; linarith) hδ

end KimPark.Increment
