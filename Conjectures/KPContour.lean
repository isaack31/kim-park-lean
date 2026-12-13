import Conjectures.KPTransfer
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Log-polar deformation without assuming a contour integral inequality.
For the intended application f(w) = G(r exp w) exp(-n w). The two horizontal
edges are separate traces even though their images coincide in the z-plane. -/
noncomputable section
namespace KimPark.Sharp
open MeasureTheory Set Real
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

def width : ℝ := Real.log 1.018
lemma width_pos : 0 < width := Real.log_pos (by norm_num)
lemma exp_width : exp width = 1.018 := Real.exp_log (by norm_num)

lemma contDensity {J : ℝ → ℝ} (n : ℕ) (hj : ContinuousOn J (Icc 0 0.018)) :
    ContinuousOn (density J n) (Icc 0 0.018) := by
  refine hj.div (continuousOn_const.add continuousOn_id |>.pow _) ?_
  intro x hx
  have h : 0 ≤ x := hx.1
  exact ne_of_gt (by change 0 < (1+x)^(n+1); positivity)

lemma subst_jump (n : ℕ) {J : ℝ → ℝ} (hj : ContinuousOn J (Icc 0 0.018)) :
    (∫ x in (0:ℝ)..width, J (exp x - 1) / (exp x)^n) =
      ∫ δ in (0:ℝ)..0.018, density J n δ := by
  have h : ContinuousOn (density J n) ((fun x => exp x - 1) '' uIcc 0 width) := by
    refine (contDensity n hj).mono ?_
    rintro _ ⟨x,hx,rfl⟩
    rw [uIcc_of_le width_pos.le] at hx
    exact ⟨sub_nonneg.mpr (one_le_exp_iff.mpr hx.1),
      by linarith [exp_le_exp.mpr hx.2, exp_width]⟩
  have t := intervalIntegral.integral_comp_mul_deriv'
    (fun x _ => (hasDerivAt_exp x).sub_const 1) continuous_exp.continuousOn h
  rw [exp_zero, sub_self, exp_width, show (1.018:ℝ)-1=0.018 by norm_num] at t
  rw [← t]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Function.comp_apply, density,
    show 1 + (exp x - 1) = exp x by ring, pow_succ]
  field_simp

structure StripTrace (n : ℕ) (J : ℝ → ℝ) (coef : ℝ) where
  f : ℂ → ℂ
  continuous : ContinuousOn f (Complex.reProdIm (Icc 0 width) (Icc 0 (2*π)))
  analytic : DifferentiableOn ℂ f (Complex.reProdIm (Ioo 0 width) (Ioo 0 (2*π)))
  inner : (∫ θ in (0:ℝ)..2*π, f (θ * Complex.I)) = ↑(2*π*coef)
  outer : ∀ θ ∈ Icc (0:ℝ) (2*π), ‖f (width + θ * Complex.I)‖ ≤ 3/1.018^n
  jump : ∀ x ∈ Icc (0:ℝ) width,
    f x - f (x + ↑(2*π:ℝ) * Complex.I) =
      ↑(J (exp x - 1) / exp x ^ n) * (2 * Complex.I)

theorem deform {n : ℕ} {J : ℝ → ℝ} {coef : ℝ} (s : StripTrace n J coef)
    (hj : ContinuousOn J (Icc 0 0.018)) :
    (∫ δ in (0:ℝ)..0.018, density J n δ)/π - 3/1.018^n ≤ coef := by
  have pp : (0:ℝ) ≤ 2*π := by positivity
  have bar (t : ℝ) (ht : t ∈ Icc (0:ℝ) (2*π)) :
      IntervalIntegrable (fun x : ℝ => s.f (x + t * Complex.I)) volume 0 width := by
    apply ContinuousOn.intervalIntegrable
    refine s.continuous.comp (by fun_prop) ?_
    intro x hx
    rw [uIcc_of_le width_pos.le] at hx
    simpa [Complex.mem_reProdIm] using And.intro hx ht
  have b := bar 0 ⟨le_rfl,pp⟩
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at b
  have lips :
      (∫ x in (0:ℝ)..width, s.f x) -
      (∫ x in (0:ℝ)..width, s.f (x + ↑(2*π:ℝ)*Complex.I)) =
      ↑(∫ δ in (0:ℝ)..0.018, density J n δ) * (2*Complex.I) := by
    rw [← intervalIntegral.integral_sub b (bar _ ⟨pp,le_rfl⟩), ← subst_jump n hj,
      ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le width_pos.le]
    exact s.jump
  let w : ℂ := ⟨width,2*π⟩
  have c := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    s.f 0 w (by simpa only [w,Complex.zero_re,Complex.zero_im,
      uIcc_of_le width_pos.le,uIcc_of_le pp] using s.continuous)
    (by simpa only [w,Complex.zero_re,Complex.zero_im,min_eq_left width_pos.le,
      max_eq_right width_pos.le,min_eq_left pp,max_eq_right pp] using s.analytic)
  simp only [w,Complex.zero_re,Complex.zero_im,Complex.ofReal_zero,zero_mul,add_zero,
    zero_add,smul_eq_mul] at c
  rw [lips, s.inner] at c
  let E := ∫ θ in (0:ℝ)..2*π, s.f (width + θ * Complex.I)
  have he : ‖E‖ ≤ 3/(1.018:ℝ)^n * (2*π) := by
    have q := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun θ : ℝ => s.f (width + θ * Complex.I)) (a := 0) (b := 2*π)
      (C := 3/1.018^n) (fun θ hθ => s.outer θ (by
        rw [uIoc_of_le pp] at hθ
        exact ⟨hθ.1.le,hθ.2⟩))
    rwa [sub_zero,abs_of_nonneg pp] at q
  have eq := congrArg Complex.im c
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.zero_im,zero_mul,mul_zero,add_zero,zero_add,mul_one,one_mul] at eq
  have el := (abs_le.mp ((Complex.abs_re_le_norm E).trans he)).1
  rw [sub_le_iff_le_add, div_le_iff₀ Real.pi_pos]
  change (∫ δ in (0:ℝ)..0.018, density J n δ)*2 + E.re - 2*π*coef = 0 at eq
  linarith
end KimPark.Sharp
