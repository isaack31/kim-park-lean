import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Local real inequalities for Sections 2–5 of the supremum argument.
The variables called D₂,D₃,D₄ in the paper are evaluated at a single point.
No analytic continuation is assumed or asserted by the purely local lemmas. -/
namespace KimPark.Sharp
open Real

theorem critical_order {η ξ U V spill : ℝ} (h : η - exp (-η) ≥ U + spill)
    (e : ξ - exp (-ξ) = V) (gap : V - U < spill) : ξ < η := by
  by_contra! hle
  have := Real.exp_le_exp.mpr (neg_le_neg hle)
  linarith

theorem critical_factor {r ρ η ξ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ r) (he : ξ ≤ η) :
    1 ≤ (1 / (ρ * exp ξ)) * r * exp η := by
  have p := mul_le_mul hr' (exp_le_exp.mpr he) (exp_pos ξ).le (hr.trans_le hr').le
  rw [mul_assoc, one_div, inv_mul_eq_div]
  exact (one_le_div (by positivity)).mpr p

theorem moments {x l₁ l₂ l₃ l₄ : ℝ}
    (hx : 0 ≤ x) (hi : x ≤ 1.863) (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (h12 : l₂ ≤ x*l₁) (h23 : l₃ ≤ x*l₂) (h34 : l₄ ≤ x*l₃) :
    l₁ + l₂ ≤ (1+x)*l₁ ∧ l₁+3*l₂+l₃ ≤ 3.53*(l₁+l₂) ∧
    l₁+7*l₂+6*l₃+l₄ ≤ 16*(l₁+l₂) := by
  have a := h12.trans (mul_le_mul_of_nonneg_right hi h₁)
  have b := h23.trans (mul_le_mul_of_nonneg_right hi h₂)
  have c := h34.trans ((mul_le_mul_of_nonneg_left b hx).trans
    (mul_le_mul_of_nonneg_right hi (by positivity)))
  exact ⟨by linarith, by linarith, by linarith⟩

/-- At the right wall the real deficit forces a strict excess of the imaginary part. -/
theorem wall_excess {δ b D₂ D₃ I : ℝ} (hd : 0 < δ) (hb : 0 < b)
    (mom : D₃ ≤ 3.53*D₂) (realPart : 0.93*b^2*D₂/2 ≤ 0.77*δ)
    (imagPart : b*(1+δ-b^2*D₃/6) ≤ I) : b < I := by
  have h : b^2 * D₃ / 6 < δ := by
    linarith [mul_le_mul_of_nonneg_left mom (sq_nonneg b)]
  linarith [mul_lt_mul_of_pos_left h hb]

/-- Obtained from the derivative comparison and the cosine deficit on the cut. -/
theorem lip_bounds {δ b h D₂ L : ℝ}
    (hd : 0 < δ) (hi : δ ≤ 0.018) (hb : 0 < b)
    (dh : 2.2*h ≤ 1.11*δ) (dlo : 2.2 ≤ D₂) (dhi : D₂ ≤ 3)
    (lo : 0.55*δ - 1.11*δ*h ≤ L) (up : L ≤ 0.77*δ)
    (coslo : 0.96*b^2*D₂/2 ≤ L) (coshi : L ≤ b^2*D₂/2) :
    h ≤ 0.51*δ ∧ Real.sqrt δ < 1.8*b ∧ b^2 ≤ 0.8*δ := by
  have H : h ≤ 0.51*δ := by linarith
  have w : h ≤ 0.01 := by linarith
  refine ⟨H, (Real.sqrt_lt hd.le (by positivity)).mpr ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left w hd.le, mul_le_mul_of_nonneg_left dhi (sq_nonneg b)]
  · linarith [mul_le_mul_of_nonneg_left dlo (sq_nonneg b)]

/-- A cubic sine estimate with divisor 4 suffices in place of divisor 6:
(1+δ)(1-.51δ)(1-.20δ) suffices since the lip estimate gives b > sqrt δ / 1.8. -/
theorem jump {δ b h A : ℝ} (hd : 0 < δ) (hi : δ ≤ 0.018) (hb : 0 < b)
    (ha : 1 ≤ A) (hh : h ≤ 0.51*δ) (root : Real.sqrt δ < 1.8*b)
    (sq : b^2 ≤ 0.8*δ) :
    0.15*δ*Real.sqrt δ < A*(1+δ)*exp (-h)*sin b - b := by
  have hsin : b*(1-0.20*δ) ≤ sin b := by
    have le : b ≤ 1 := le_of_sq_le_sq (by linarith only [sq,hi]) zero_le_one
    linarith [sin_gt_sub_cube hb le, mul_le_mul_of_nonneg_left sq hb.le]
  have he : 1 - 0.51*δ ≤ exp (-h) := by linarith [add_one_le_exp (-h)]
  have d2 := mul_le_mul_of_nonneg_left hi hd.le
  have he' : 1+0.48*δ ≤ A*(1+δ)*exp (-h) := by
    have t := le_mul_of_one_le_left (show 0 ≤ 1+δ by positivity) ha
    apply le_trans _ (mul_le_mul t he (by linarith) (by linarith))
    linarith only [hd,d2]
  have t := mul_le_mul he' hsin (by exact mul_nonneg hb.le (by linarith)) (by linarith)
  have k : 1+0.27*δ ≤ (1+0.48*δ)*(1-0.20*δ) := by linarith only [hd,d2]
  linarith [mul_le_mul_of_nonneg_left k hb.le, mul_lt_mul_of_pos_left root hd]

end KimPark.Sharp
