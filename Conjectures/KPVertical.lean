import Conjectures.KPSpectrum
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Termwise vertical differentiation uses only the first moment.
There is no need to postulate a second expansion for the derivative. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
open Complex (I)
set_option maxHeartbeats 1000000

lemma wave_norm {p : ℝ} (h : 0 ≤ p) (x : ℝ) : ‖wave p x‖ = p := by
  simp [wave,Complex.norm_exp,abs_of_nonneg h]

private lemma wave_deriv (i : Idx) (θ p b : ℝ) :
    HasDerivAt (fun t => wave p (phase i θ t))
      (wave (p*i.2) (phase i θ b) * I) b := by
  have dt : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 b := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt b (hasDerivAt_id' b))
  have d := ((((dt.const_mul (i.2:ℂ)).const_add (((i.1:ℂ)+1)*θ)).mul_const I).cexp).const_mul (p:ℂ)
  unfold wave phase
  push_cast
  convert d using 1
  ring

lemma vertical_sum {f : ℂ → ℂ} {a θ : ℝ} (t : Weights) (df : Differentiable ℂ f)
    (value : ∀ y : ℂ, y.re = a → HasSum (fun i => wave (t.p i) (phase i θ y.im)) (f y))
    (y : ℂ) (e : y.re = a) :
    HasSum (fun i => wave (t.p i*i.2) (phase i θ y.im)) (deriv f y) := by
  let z (x : ℝ) := (a:ℂ) + x*I
  have eq (x : ℝ) : HasSum (fun i => wave (t.p i) (phase i θ x)) (f (z x)) := by
    simpa [z] using value (z x) (by simp [z])
  have nn (i : Idx) : 0 ≤ t.p i*i.2 := mul_nonneg (t.nonneg i) (by positivity)
  have fsum := hasDerivAt_tsum t.m1.summable (fun i x => wave_deriv i θ (t.p i) x)
    (fun i x => by rw [norm_mul,Complex.norm_I,mul_one,wave_norm (nn i)])
    (eq 0).summable y.im
  have dz : HasDerivAt z I y.im := by
    have dt : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 y.im := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y.im (hasDerivAt_id' y.im))
    simpa [z] using ((dt.mul_const I).const_add (a:ℂ))
  have d := (df (z y.im)).hasDerivAt.comp y.im dz
  have u := d.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun x => (eq x).tsum_eq))
  have k := fsum.unique u
  rw [tsum_mul_right,show z y.im = y by unfold z; rw [← e]; exact Complex.re_add_im y] at k
  rw [← mul_right_cancel₀ Complex.I_ne_zero k]
  exact (Summable.of_norm_bounded t.m1.summable (fun i => (wave_norm (nn i) _).le)).hasSum

end KimPark.Sharp
