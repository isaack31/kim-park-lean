import Conjectures.KPImplicit

/-! No argument principle is needed. A putative pair of fixed points must
lie in a narrow cap. There the imaginary part of the divided difference
cannot vanish, by Rolle's theorem along their chord. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
set_option maxHeartbeats 1300000

private theorem chord {f : ℂ → ℂ} {a b : ℂ}
    (df : Differentiable ℂ f) (ha : f a = a) (hb : f b = b) (ne : a ≠ b) :
    ∃ t ∈ Ioo (0:ℝ) 1, (deriv f (a + (t : ℂ)*(b-a))).im = 0 := by
  let p (t : ℝ) := a + (t:ℂ)*(b-a)
  let g (t : ℝ) := ((f (p t) - a)/(b-a)).im
  have hd (t : ℝ) : HasDerivAt g (deriv f (p t)).im t := by
    have dt : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t))
    have dp : HasDerivAt p (b-a) t := by
      simpa [p] using ((dt.mul_const (b-a)).const_add a)
    have h := (((df (p t)).hasDerivAt.comp t dp).sub_const a).div_const (b-a)
    rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr ne.symm)] at h
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have he : g 0 = g 1 := by
    simp [g,p,ha,hb,div_self (sub_ne_zero.mpr ne.symm)]
  exact exists_hasDerivAt_eq_zero zero_lt_one
    (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt) |>.continuousOn)
    he (fun t _ => hd t)

/-- A horizontal cutoff in a disk bounds the imaginary component. -/
lemma im_sq_bound {y : ℂ} {a b : ℝ} (p : 0 ≤ a) (l : a ≤ y.re) (u : ‖y‖ ≤ b) :
    y.im^2 ≤ b^2-a^2 := by
  linarith only [Complex.sq_norm_sub_sq_re y,pow_le_pow_left₀ p l 2,
    pow_le_pow_left₀ (norm_nonneg y) u 2]

structure Sector (f : ℂ → ℂ) (η θ : ℝ) : Prop where
  low : 0.59 ≤ η
  high : η ≤ 0.622
  nonneg : 0 ≤ θ
  diff : Differentiable ℂ f
  size : ∀ y : ℂ, y.re ≤ η → ‖f y‖ ≤ η + 0.014
  slope : ∀ y : ℂ, y.re ≤ η → ‖deriv f y‖ * (1+η-y.re) ≤ 1.02
  angle : ∀ y : ℂ, η-0.021 ≤ y.re → y.re ≤ η → 0 ≤ y.im →
    y.im ≤ 0.36 → 0.7 ≤ θ → (f y).re < η-0.021
  turn : ∀ y : ℂ, η-0.09 ≤ y.re → y.re ≤ η → 0 ≤ y.im →
    y.im^2 ≤ 0.123 → θ < 0.7 → 0 < θ + y.im → 0 < (deriv f y).im
  real : ∀ y : ℂ, θ = 0 → y.re ≤ η → y.im = 0 → f y = y → y.re = η

namespace Sector
variable {f : ℂ → ℂ} {η θ : ℝ} (s : Sector f η θ)
include s

lemma contract {a b : ℂ} {d : ℝ} (p : 0 ≤ d)
    (ha : a.re ≤ η-d) (hb : b.re ≤ η-d) :
    ‖f a - f b‖ ≤ 1.02/(1+d)*‖a-b‖ := by
  have cv : Convex ℝ {y : ℂ | y.re ≤ η-d} :=
    convex_halfSpace_le Complex.reLm.isLinear _
  refine cv.norm_image_sub_le_of_norm_deriv_le (fun y _ => s.diff y) ?_ hb ha
  intro y hy
  change y.re ≤ η-d at hy
  rw [le_div_iff₀ (by linarith : 0 < 1+d)]
  exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)).trans (s.slope y (by linarith))

lemma close {a b : ℂ} (_ha : a.re ≤ η) (hb : b.re ≤ η)
    (ea : f a = a) (eb : f b = b) (ne : a ≠ b) : η-0.09 ≤ a.re := by
  by_contra! h
  let c := (a+b)/2
  have hc : c.re ≤ η-0.045 := by simp [c]; linarith
  have h₁ := s.contract (d := 0.045) (a := a) (b := c) (by norm_num) (by linarith) hc
  have h₂ := s.contract (d := 0) (a := c) (b := b) (by norm_num) (by linarith) (by linarith)
  have two : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [show a-c = (a-b)/2 by unfold c; ring, norm_div, two] at h₁
  rw [show c-b = (a-b)/2 by unfold c; ring, norm_div, two] at h₂
  have ht := dist_triangle (f a) (f c) (f b)
  simp only [dist_eq_norm] at ht
  rw [ea] at h₁
  rw [eb] at h₂
  rw [ea,eb] at ht
  linarith [norm_pos_iff.mpr (sub_ne_zero.mpr ne)]

lemma cap {y : ℂ} (a : η-0.09 ≤ y.re) (b : y.re ≤ η) (e : f y = y) :
    y.im^2 ≤ 0.123 := by
  have k := s.size y b
  rw [e] at k
  linarith only [s.high,im_sq_bound (by linarith [s.low]) a k]

lemma narrow {y : ℂ} (a : η-0.021 ≤ y.re) (b : y.re ≤ η) (c : 0 ≤ y.im)
    (e : f y = y) : θ < 0.7 := by
  by_contra! t
  have cap := s.cap (by linarith : η-0.09 ≤ y.re) b e
  have k := s.angle y a b c (le_of_sq_le_sq (cap.trans (by norm_num)) (by norm_num)) t
  rw [e] at k
  linarith

lemma simple {a : ℂ} (ha : a.re ≤ η) (pa : 0 ≤ a.im) (ea : f a = a)
    (hp : 0 < θ + a.im) : deriv f a ≠ 1 := by
  intro h
  have d := s.slope a ha
  rw [h,norm_one] at d
  have l : η-0.021 ≤ a.re := by linarith
  have u := s.turn a (by linarith) ha pa (s.cap (by linarith) ha ea)
    (s.narrow l ha pa ea) hp
  simp [h] at u

lemma unique {a b : ℂ} (ha : a.re ≤ η) (hb : b.re ≤ η)
    (pa : 0 ≤ a.im) (pb : 0 ≤ b.im) (ea : f a = a) (eb : f b = b) : a = b := by
  by_contra ne
  have ca := s.close ha hb ea eb ne
  have cb := s.close hb ha eb ea (Ne.symm ne)
  have small : θ < 0.7 := by
    by_cases h : η-0.021 ≤ a.re
    · exact s.narrow h ha pa ea
    by_cases k : η-0.021 ≤ b.re
    · exact s.narrow k hb pb eb
    have q := s.contract (d := 0.021) (by norm_num) (not_le.mp h).le (not_le.mp k).le
    rw [ea,eb] at q
    linarith [norm_pos_iff.mpr (sub_ne_zero.mpr ne)]
  obtain ⟨t,⟨pt,qt⟩,ht⟩ := chord s.diff ea eb ne
  let y := a + (t:ℂ)*(b-a)
  have re : y.re = (1-t)*a.re+t*b.re := by simp [y]; ring
  have im : y.im = (1-t)*a.im+t*b.im := by simp [y]; ring
  have hy : 0 ≤ y.im := by rw [im]; nlinarith
  have pos : 0 < θ + y.im := by
    by_contra! h
    have z : θ = 0 := by linarith [s.nonneg]
    have u : a.im = 0 := by nlinarith
    have v : b.im = 0 := by nlinarith
    exact ne (Complex.ext ((s.real a z ha u ea).trans (s.real b z hb v eb).symm) (u.trans v.symm))
  have bound : y.im^2 ≤ 0.123 := by
    have a1 := s.cap ca ha ea
    have b1 := s.cap cb hb eb
    rcases le_total a.im b.im with h|h
    · have h' : y.im ≤ b.im := by nlinarith
      nlinarith
    · have h' : y.im ≤ a.im := by nlinarith
      nlinarith
  have lo : η-0.09 ≤ y.re := by nlinarith
  have up : y.re ≤ η := by nlinarith
  exact (s.turn y lo up hy bound small pos).ne' ht

end Sector
end KimPark.Sharp
