import Conjectures.KPContour
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Extract the inner circle coefficient from an absolutely convergent trace.
The continuation is a single function, independent of the order being tested. -/
noncomputable section
namespace KimPark.Sharp
open MeasureTheory Set Real
open Complex (I)
set_option maxHeartbeats 1500000

def mode (k n : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (((k:ℂ)-n)*I*θ)

lemma mode_norm (k n : ℕ) (θ : ℝ) : ‖mode k n θ‖ = 1 := by
  simp [mode,Complex.norm_exp]

theorem mode_integral (k n : ℕ) :
    (∫ θ in (0:ℝ)..2*π, mode k n θ) = if k=n then ↑(2*π:ℝ) else 0 := by
  by_cases h : k = n
  · subst k
    simp [mode,intervalIntegral.integral_const]
  have ne : ((k:ℂ)-n)*I ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) Complex.I_ne_zero
  have he : Complex.exp (((k:ℂ)-n)*I*↑(2*π:ℝ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I ((k:ℤ)-n) using 2
    push_cast
    ring
  unfold mode
  rw [integral_exp_mul_complex ne, he, if_neg h]
  simp

lemma extract {a : ℕ → ℝ} {g : ℝ → ℂ} (n : ℕ)
    (abs : Summable (fun k => |a k|))
    (trace : ∀ θ ∈ Icc 0 (2*π), HasSum (fun k => (a k : ℂ)*mode k n θ) (g θ)) :
    (∫ θ in (0:ℝ)..2*π, g θ) = ↑(2*π*a n) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := 2*π)
    (F := fun k θ => (a k : ℂ)*mode k n θ) (f := g)
    (fun k _ => |a k|)
    (fun k => (show Continuous (fun θ => (a k : ℂ)*mode k n θ) by unfold mode; fun_prop).aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall (fun θ _ => by simp [mode_norm]))
    (Filter.Eventually.of_forall (fun _ _ => abs)) (intervalIntegrable_const (c := ∑' k, |a k|))
    (Filter.Eventually.of_forall (fun θ hθ => trace θ (by
      rw [uIoc_of_le (by positivity : (0:ℝ) ≤ 2*π)] at hθ
      exact ⟨hθ.1.le,hθ.2⟩)))
  simp_rw [intervalIntegral.integral_const_mul,mode_integral] at h
  rw [← h.tsum_eq, tsum_eq_single n]
  · simp [mul_comm]
  · intro j hj
    simp [hj]

structure Continuation (a : ℕ → ℝ) (J : ℝ → ℝ) where
  G : ℂ → ℂ
  continuous : ContinuousOn G (Complex.reProdIm (Icc 0 width) (Icc 0 (2*π)))
  analytic : DifferentiableOn ℂ G (Complex.reProdIm (Ioo 0 width) (Ioo 0 (2*π)))
  series : ∀ θ ∈ Icc (0:ℝ) (2*π),
    HasSum (fun k => (a k : ℂ)*Complex.exp (k*(θ*I))) (G (θ*I))
  bounded : ∀ θ ∈ Icc (0:ℝ) (2*π), ‖G (width + θ*I)‖ ≤ 3
  lips : ∀ x ∈ Icc (0:ℝ) width,
    G x - G (x + ↑(2*π:ℝ)*I) = ↑(J (exp x - 1)) * (2*I)

theorem Continuation.regular {a : ℕ → ℝ} {J : ℝ → ℝ} (s : Continuation a J) :
    ContinuousOn J (Icc 0 0.018) := by
  let t (δ : ℝ) := log (1+δ)
  have ht : ContinuousOn t (Icc 0 0.018) :=
    (continuousOn_const.add continuousOn_id).log (by
      intro δ hδ
      change 1 + δ ≠ 0
      linarith [hδ.1])
  have rangeT (δ : ℝ) (h : δ ∈ Icc (0:ℝ) 0.018) : t δ ∈ Icc 0 width :=
    ⟨log_nonneg (by linarith [h.1]), log_le_log (by linarith [h.1]) (by linarith [h.2])⟩
  have side (y : ℝ) (hy : y ∈ Icc (0:ℝ) (2*π)) :
      ContinuousOn (fun δ => s.G (t δ + y*I)) (Icc 0 0.018) := by
    refine s.continuous.comp ((Complex.continuous_ofReal.comp_continuousOn ht).add continuousOn_const) ?_
    intro δ hδ
    simpa [Complex.mem_reProdIm] using And.intro (rangeT δ hδ) hy
  have h := (side 0 ⟨le_rfl,by positivity⟩).sub (side (2*π) ⟨by positivity,le_rfl⟩)
  apply ((Complex.continuous_im.comp_continuousOn h).div_const 2).congr
  intro δ hδ
  have e := s.lips _ (rangeT δ hδ)
  rw [show exp (t δ) - 1 = δ by unfold t; rw [exp_log (by linarith [hδ.1])]; ring] at e
  have he := congrArg Complex.im e
  simp at he ⊢
  linarith

def Continuation.weighted {a : ℕ → ℝ} {J : ℝ → ℝ} (s : Continuation a J) (n : ℕ) :
    StripTrace n J (a n) where
  f w := s.G w * Complex.exp (-(n:ℂ)*w)
  continuous := s.continuous.mul (by fun_prop)
  analytic := s.analytic.mul (by fun_prop)
  inner := by
    have sm : Summable (fun k => |a k|) := by
      simpa using (s.series 0 ⟨le_rfl,by positivity⟩).summable.norm
    apply extract n sm
    intro θ hθ
    refine (s.series θ hθ |>.mul_right (Complex.exp (-(n:ℂ)*(θ*I)))).congr_fun ?_
    intro k
    rw [mul_assoc, ← Complex.exp_add]
    unfold mode
    congr 2
    ring
  outer := by
    intro θ hθ
    rw [norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.natCast_re,
      Complex.add_re,Complex.I_re,Complex.I_im,Complex.natCast_im,
      Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,neg_mul,
      Real.exp_neg,Real.exp_nat_mul,exp_width]
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right (s.bounded θ hθ)
      (by positivity : 0 ≤ ((1.018:ℝ)^n)⁻¹)
  jump := by
    intro x hx
    have e : Complex.exp (-(n:ℂ)*(↑(2*π:ℝ)*I)) = 1 := by
      rw [neg_mul, Complex.exp_neg]
      push_cast
      rw [Complex.exp_nat_mul_two_pi_mul_I,inv_one]
    rw [mul_add (-(n:ℂ)),Complex.exp_add,e,mul_one,← sub_mul,s.lips x hx,
        neg_mul,Complex.exp_neg,Complex.exp_nat_mul,← Complex.ofReal_exp]
    push_cast
    ring
end KimPark.Sharp
