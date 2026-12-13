import Conjectures.KPAngles

/-! A positive expansion in z and exp y. Index (n,j) denotes
z^(n+1) exp(j y). The radial factors are included in p. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
open Complex (I)
set_option maxHeartbeats 1300000

abbrev Idx := ℕ × ℕ
def phase (i : Idx) (θ b : ℝ) := ((i.1:ℝ)+1)*θ + i.2*b
def wave (x α : ℝ) : ℂ := x * Complex.exp (α*I)
def firstTwo (i : Idx) : ℝ := if i.1 = 0 ∧ i.2 ≤ 1 then 1 else 0
def bottomWeight (i : Idx) : ℝ := if i.1 = 0 then 1 else -((i.1:ℝ)+1)

structure Weights where
  p : Idx → ℝ
  M : ℝ
  d₁ : ℝ
  d₂ : ℝ
  d₃ : ℝ
  d₄ : ℝ
  nonneg : ∀ i, 0 ≤ p i
  mass : HasSum p M
  m1 : HasSum (fun i => p i * i.2) d₁
  m2 : HasSum (fun i => p i * (i.2:ℝ)^2) d₂
  m3 : HasSum (fun i => p i * (i.2:ℝ)^3) d₃
  m4 : HasSum (fun i => p i * (i.2:ℝ)^4) d₄

structure Spectrum (f : ℂ → ℂ) (a θ : ℝ) extends Weights where
  value : ∀ y : ℂ, y.re = a → HasSum (fun i => wave (p i) (phase i θ y.im)) (f y)
  vertical : ∀ y : ℂ, y.re = a →
    HasSum (fun i => wave (p i*i.2) (phase i θ y.im)) (deriv f y)

namespace Spectrum
variable {f : ℂ → ℂ} {a θ : ℝ} (t : Spectrum f a θ) {y : ℂ}

lemma realPart (e : y.re = a) :
    HasSum (fun i => t.p i * cos (phase i θ y.im)) (f y).re := by
  simpa [wave,Complex.exp_re] using Complex.hasSum_re (t.value y e)

lemma imagPart (e : y.re = a) :
    HasSum (fun i => t.p i * sin (phase i θ y.im)) (f y).im := by
  simpa [wave,Complex.exp_im] using Complex.hasSum_im (t.value y e)

lemma dImag (e : y.re = a) :
    HasSum (fun i => t.p i * i.2 * sin (phase i θ y.im)) (deriv f y).im := by
  simpa [wave,Complex.exp_im] using Complex.hasSum_im (t.vertical y e)

lemma size (e : y.re = a) : ‖f y‖ ≤ t.M :=
  (t.value y e).norm_le_of_bounded t.mass (fun i => by
    simp [wave,Complex.norm_exp,abs_of_nonneg (t.nonneg i)])

lemma slope (e : y.re = a) : ‖deriv f y‖ ≤ t.d₁ :=
  (t.vertical y e).norm_le_of_bounded t.m1 (fun i => by
    simp [wave,Complex.norm_exp,abs_of_nonneg (t.nonneg i)])

lemma bottom (e : y.re = a) (b : y.im = 0) (p : 0 < θ) (q : θ < π)
    {l : ℝ} (hl : HasSum (fun i => t.p i * bottomWeight i) l) (pl : 0 < l) :
    0 < (f y).im := by
  apply (mul_pos pl (sin_pos_of_pos_of_lt_pi p q)).trans_le
  refine hasSum_le ?_ (hl.mul_right _) (t.imagPart e)
  intro i
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (t.nonneg i)
  by_cases k : i.1 = 0
  · simp [bottomWeight,k,phase,b]
  · have u := (abs_le.mp (sine_multiple (i.1+1) p.le q.le)).1
    push_cast at u
    simp only [phase,b,bottomWeight,if_neg k,mul_zero,add_zero,neg_mul]
    exact u

lemma deficit (e : y.re = a) {l ε : ℝ}
    (hl : HasSum (fun i => t.p i * firstTwo i) l)
    (lo : ∀ v, θ ≤ v → v ≤ θ+y.im → cos v ≤ 1-ε)
    (p : 0 ≤ y.im) : l * ε ≤ t.M - (f y).re := by
  refine hasSum_le ?_ (hl.mul_right ε) (t.mass.sub (t.realPart e))
  intro i
  rw [mul_assoc]
  have b : firstTwo i * ε ≤ 1 - cos (phase i θ y.im) := by
    unfold firstTwo
    split
    · rename_i h
      have k : (i.2:ℝ) ≤ 1 := by exact_mod_cast h.2
      have k' : 0 ≤ (i.2:ℝ) := by positivity
      have l1 : θ ≤ phase i θ y.im := by simp [phase,h.1]; positivity
      have l2 : phase i θ y.im ≤ θ+y.im := by simp [phase,h.1]; nlinarith
      linarith [lo _ l1 l2]
    · linarith [cos_le_one (phase i θ y.im)]
  simpa [mul_sub] using mul_le_mul_of_nonneg_left b (t.nonneg i)

lemma axisSlope (e : y.re = a) (h : θ = 0) (p : 0 ≤ y.im) :
    (f y).im ≤ t.d₁ * y.im := by
  refine hasSum_le ?_ (t.imagPart e) (t.m1.mul_right _)
  intro i
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (t.nonneg i)
  simp only [phase,h,mul_zero,zero_add]
  exact sin_le (by positivity)

lemma axisDeficit (e : y.re = a) (h : θ = 0) (p : 0 ≤ y.im) :
    t.d₂*(y.im^2/2)-t.d₄*(y.im^4/24) ≤ t.M-(f y).re ∧
    t.M-(f y).re ≤ t.d₂*(y.im^2/2) := by
  constructor
  · refine hasSum_le ?_ ((t.m2.mul_right _).sub (t.m4.mul_right _)) (t.mass.sub (t.realPart e))
    intro i
    simp only [phase,h,mul_zero,zero_add]
    have pi := t.nonneg i
    linear_combination t.p i * cosine_deficit (show 0 ≤ (i.2:ℝ)*y.im by positivity)
  · refine hasSum_le ?_ (t.mass.sub (t.realPart e)) (t.m2.mul_right _)
    intro i
    simp only [phase,h,mul_zero,zero_add]
    have pi := t.nonneg i
    linear_combination t.p i * one_sub_sq_div_two_le_cos (x := (i.2:ℝ)*y.im)

end Spectrum
end KimPark.Sharp
