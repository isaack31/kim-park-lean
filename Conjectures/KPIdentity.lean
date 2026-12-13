import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The identity principle with continuous limits on the imaginary axis. -/
noncomputable section
namespace KimPark.Sharp
open Set Topology Filter
open Complex (I)
set_option maxHeartbeats 850000

def west := {z : ℂ | z.re < 0}
def westCl := {z : ℂ | z.re ≤ 0}
lemma west_open : IsOpen west := isOpen_lt Complex.continuous_re continuous_const
lemma west_sub : west ⊆ westCl := fun z h => le_of_lt (show z.re < 0 from h)

structure Regular (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f west
  cont : ContinuousOn f westCl

theorem Regular.identity {f g : ℂ → ℂ} (hf : Regular f) (hg : Regular g)
    (e : ∀ t : ℝ, t < 0 → f t = g t) : EqOn f g westCl := by
  have cv : Convex ℝ west := convex_halfSpace_lt Complex.reLm.isLinear _
  have sub : (Complex.ofReal '' Iio (-1:ℝ)) ⊆ {z | f z = g z} \ {↑(-1:ℝ)} := by
    rintro _ ⟨t,ht,rfl⟩
    change t < -1 at ht
    exact ⟨e t (by linarith),fun h => ht.ne (Complex.ofReal_injective h)⟩
  have acc : ↑(-1:ℝ) ∈ closure ({z | f z = g z} \ {↑(-1:ℝ)}) := by
    apply closure_mono sub
    apply image_closure_subset_closure_image Complex.continuous_ofReal
    exact ⟨-1,by simp,rfl⟩
  have eq := (hf.diff.analyticOnNhd west_open).eqOn_of_preconnected_of_mem_closure
    (hg.diff.analyticOnNhd west_open) cv.isPreconnected (by norm_num [west] : ↑(-1:ℝ) ∈ west) acc
  exact eq.of_subset_closure hf.cont hg.cont west_sub (by simp [west,westCl])

theorem regularSum {ι : Type} {F : ι → ℂ → ℂ} {p : ι → ℝ}
    (h : ∀ i, Differentiable ℂ (F i)) (hp : Summable p)
    (le : ∀ i z, z ∈ westCl → ‖F i z‖ ≤ p i) :
    Regular (fun z => ∑' i, F i z) :=
  ⟨Complex.differentiableOn_tsum_of_summable_norm hp (fun i => (h i).differentiableOn)
    west_open (fun i z hz => le i z (west_sub hz)),
    continuousOn_tsum (fun i => (h i).continuous.continuousOn) hp le⟩

/-- Recover all imaginary arguments of an exponential sum from its real values. -/
theorem liftSum {ι : Type} {f : ℂ → ℂ} {c : ι → ℂ} (n : ι → ℕ)
    (hf : Regular f) (hc : Summable (fun i => ‖c i‖))
    (h : ∀ x : ℝ, x < 0 → HasSum (fun i => c i * Complex.exp (n i * (x:ℂ))) (f x))
    {w : ℂ} (hw : w ∈ westCl) :
    HasSum (fun i => c i * Complex.exp (n i * w)) (f w) := by
  let F (i : ι) (z : ℂ) := c i * Complex.exp (n i*z)
  have bound (i : ι) (z : ℂ) (hz : z ∈ westCl) : ‖F i z‖ ≤ ‖c i‖ := by
    unfold F
    rw [norm_mul,Complex.norm_exp]
    apply mul_le_of_le_one_right (norm_nonneg _)
    apply Real.exp_le_one_iff.mpr
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hz
  have g := regularSum (F := F) (by intro i; unfold F; fun_prop) hc bound
  have e := g.identity hf (fun x hx => (h x hx).tsum_eq) hw
  rw [← e]
  exact (Summable.of_norm_bounded hc (fun i => bound i w hw)).hasSum

end KimPark.Sharp
