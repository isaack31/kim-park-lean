import Conjectures.KPReconstruct
import Conjectures.KPIdentity
import Conjectures.KPVertical

/-! Only an identity at real, strictly smaller arguments is needed.
Lift in y first and then in log z. The derivative follows from the same
weights by dominated differentiation on the imaginary line. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
open Complex (I)
set_option maxHeartbeats 1300000

def Generates (m : ℕ) (r x a : ℝ) (t : Weights) : Prop :=
  ∀ u v : ℝ, u < 0 → v < 0 →
    HasSum (fun i => ((t.p i * exp (((i.1:ℝ)+1)*u) * exp (i.2*v) : ℝ) : ℂ))
      (Phi m r ↑(x+u) ↑(a+v))

def RealRows (m : ℕ) (r η : ℝ) : Prop :=
  ∀ x ∈ Icc 0 width, ∀ a : ℝ, a ≤ η → ∃ t : Weights,
    Generates m r x a t ∧ Radial t a η (excess x)

private theorem twoLift {F : ℂ → ℂ → ℂ} {a : ℝ} {w : ℂ} {t : Weights}
    (gen : ∀ u v : ℝ, u < 0 → v < 0 →
      HasSum (fun i => ((t.p i * exp (((i.1:ℝ)+1)*u) * exp (i.2*v) : ℝ) : ℂ))
        (F ↑(w.re+u) ↑(a+v)))
    (an : ∀ z : ℂ, z.re ≤ w.re → ∀ u, AnalyticAt ℂ (Function.uncurry F) (z,u))
    (y : ℂ) (e : y.re = a) :
    HasSum (fun i => wave (t.p i) (phase i w.im y.im)) (F w y) := by
  let c (u : ℝ) (i : Idx) := (t.p i:ℂ)*Complex.exp (((i.1:ℂ)+1)*u)
  have first (u : ℝ) (hu : u < 0) :
      HasSum (fun i => c u i * Complex.exp (i.2 * (y.im*I))) (F ↑(w.re+u) y) := by
    have d : Differentiable ℂ (fun z : ℂ => F ↑(w.re+u) (a+z)) := by
      intro z
      have l : (↑(w.re+u):ℂ).re ≤ w.re := by simp; linarith
      exact (an _ l (a+z)).curry_right.differentiableAt.comp z
        (f := fun u : ℂ => (a:ℂ)+u) (g := F ↑(w.re+u))
        ((differentiableAt_const _).add differentiableAt_id)
    have sm : Summable (fun i => ‖c u i‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ t.mass.summable
      intro i
      unfold c
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (t.nonneg i),Complex.norm_exp]
      apply mul_le_of_le_one_right (t.nonneg i)
      apply exp_le_one_iff.mpr
      simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.natCast_re,
        Complex.one_re,Complex.ofReal_im,mul_zero,sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hu.le
    have z := liftSum (fun i : Idx => i.2) ⟨d.differentiableOn,d.continuous.continuousOn⟩ sm
      (fun v hv => by simpa [c,Complex.ofReal_exp] using gen u v hu hv)
      (w := y.im*I) (by simp [westCl])
    rwa [show (a:ℂ)+y.im*I = y by rw [← e]; exact Complex.re_add_im y] at z
  let A (i : Idx) := (t.p i:ℂ) * Complex.exp (i.2 * (y.im*I))
  have sA : Summable (fun i => ‖A i‖) := by
    convert t.mass.summable using 1
    funext i
    simp [A,Complex.norm_exp,abs_of_nonneg (t.nonneg i)]
  have da (z : ℂ) (hz : z ∈ westCl) :
      DifferentiableAt ℂ (fun v : ℂ => F (w.re + v) y) z := by
    have l : ((w.re:ℂ)+z).re ≤ w.re := by simpa [westCl] using hz
    exact (an _ l y).curry_left.differentiableAt.comp z (f := fun u : ℂ => ↑w.re+u)
      (g := fun w' => F w' y) ((differentiableAt_const _).add differentiableAt_id)
  have R : Regular (fun v : ℂ => F (w.re + v) y) :=
    ⟨fun z hz => (da z (west_sub hz)).differentiableWithinAt,
      fun z hz => (da z hz).continuousAt.continuousWithinAt⟩
  have sm := liftSum (fun i : Idx => i.1+1) R sA (by
    intro u hu
    have k := first u hu
    rw [Complex.ofReal_add] at k
    apply k.congr_fun
    intro i
    unfold c A
    push_cast
    ring) (w := w.im*I) (by simp [westCl])
  rw [Complex.re_add_im] at sm
  apply sm.congr_fun
  intro i
  unfold A wave phase
  push_cast
  rw [mul_assoc,← Complex.exp_add]
  congr 2
  ring

theorem Generates.wave_sum {m : ℕ} {r a : ℝ} {w : ℂ} {t : Weights}
    (gen : Generates m r w.re a t) (p : 0 ≤ r) (q : r ≤ 0.25) (h : w ∈ upper)
    (y : ℂ) (e : y.re = a) :
    HasSum (fun i => wave (t.p i) (phase i w.im y.im)) (Phi m r w y) := by
  exact twoLift gen (fun _ hz => Phi_analytic_le m p q (hz.trans h.1.2)) y e

/-- The expansion and its vertical derivative on the same line. -/
def Generates.spectrum {m : ℕ} {r a : ℝ} {w : ℂ} {t : Weights}
    (gen : Generates m r w.re a t) (p : 0 ≤ r) (q : r ≤ 0.25) (h : w ∈ upper) :
    Spectrum (Phi m r w) a w.im :=
  ⟨t, gen.wave_sum p q h, vertical_sum t
    (fun y => (Phi_analytic m p q (upper_band h) y).curry_right.differentiableAt)
    (gen.wave_sum p q h)⟩

theorem bounds_of_real {m : ℕ} {r η : ℝ} (p : 0 ≤ r) (q : r ≤ 0.25)
    (lo : 0.59 ≤ η) (hi : η ≤ 0.622) (rows : RealRows m r η) : Bounds m r η := by
  refine ⟨lo,hi,?_⟩
  intro w h a ha
  obtain ⟨t,gen,d⟩ := rows w.re h.1 a ha
  exact ⟨gen.spectrum p q h,d⟩

end KimPark.Sharp
