import Conjectures.KPBranch

/-! Identification of a solution on the circle with the continued branch.
The vertical comparison only uses a non-strict derivative estimate. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
open scoped ComplexConjugate
open Complex (I)

lemma inner_mem {φ : ℂ → ℂ → ℂ} {η : ℝ} (s : StripMap φ η)
    {w y : ℂ} (hw : w ∈ upper)
    (bound : ∀ a : ℂ, a.re ≤ η → ‖deriv (φ w) a‖ ≤ 1)
    (fix : φ w y = y) (le : y.re ≤ η)
    (axis : w.im = 0 ∨ w.im = π → y.im = 0) : y ∈ window η := by
  have sec := s.sector w hw
  have sm := sec.size y le
  rw [fix] at sm
  have n : ‖y‖ ≤ 0.65 := by linarith [sec.high]
  refine ⟨n,le,?_⟩
  by_contra! h
  have b : 0 < w.im := hw.2.1.lt_of_ne (fun e => h.ne (axis (.inl e.symm)))
  have c : w.im < π := hw.2.2.lt_of_ne (fun e => h.ne (axis (.inr e)))
  let a := (y.re : ℂ)
  have aK : a ∈ window η := by
    refine ⟨?_,le,le_refl _⟩
    rw [show a = (y.re:ℂ) by rfl, Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm y).trans n
  have pos := s.bottom w hw b c a aK rfl
  have cv : Convex ℝ {z : ℂ | z.re ≤ η} := convex_halfSpace_le Complex.reLm.isLinear _
  have g : ‖φ w a - φ w y‖ ≤ 1 * ‖a-y‖ :=
    cv.norm_image_sub_le_of_norm_deriv_le (fun z _ => sec.diff z) bound le le
  have d : ‖a-y‖ = -y.im := by
    have e : a-y = -(y.im:ℂ)*I := by
      apply Complex.ext <;> simp [a]
    rw [e,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_neg h,Complex.norm_I,mul_one]
  rw [fix,d,one_mul] at g
  have k := (Complex.im_le_norm (φ w a - y)).trans g
  rw [Complex.sub_im] at k
  linarith

lemma inner_upper {θ : ℝ} (h : θ ∈ Icc 0 π) : (θ:ℂ)*I ∈ upper := by
  simpa [upper,Complex.mem_reProdIm,width_pos.le] using h

lemma inner_band {θ : ℝ} (h : θ ∈ Icc 0 (2*π)) : (θ:ℂ)*I ∈ band := by
  simpa [band,Complex.mem_reProdIm,width_pos.le] using h

lemma positive_band {x : ℝ} (h : x ∈ Icc 0 width) : (x:ℂ) ∈ upper := by
  simpa [upper,Complex.mem_reProdIm,pi_pos.le] using h

end KimPark.Sharp
