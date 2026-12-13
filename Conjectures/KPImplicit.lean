import Conjectures.KPFourier
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.ReImTopology

/-! Local inversion of (w,y) ↦ (w,y - Φ(w,y)). This requires a nonzero
vertical derivative of the residual, without assuming any branch exists. -/
noncomputable section
namespace KimPark.Sharp
open Set Filter Topology
set_option maxHeartbeats 800000

theorem localRoot {φ : ℂ → ℂ → ℂ} {w y d : ℂ}
    (h : AnalyticAt ℂ (Function.uncurry φ) (w,y))
    (dy : HasDerivAt (φ w) d y) (nd : d ≠ 1) (fix : φ w y = y) :
    ∃ g : ℂ → ℂ, g w = y ∧ DifferentiableAt ℂ g w ∧
      (∀ᶠ u in 𝓝 w, φ u (g u) = g u) ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (w,y), φ p.1 p.2 = p.2 → g p.1 = p.2 := by
  let L := fderiv ℂ (Function.uncurry φ) (w,y)
  have hl : L (0,1) = d := by
    have e := h.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y w).prodMk (hasDerivAt_id' y))
    exact e.unique dy
  let A := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ - L)
  have hk : LinearMap.ker A = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a,b⟩ hp
    change (a,b-L (a,b)) = ((0,0) : ℂ × ℂ) at hp
    obtain ⟨rfl,hb⟩ := Prod.mk.inj hp
    rw [show ((0,b) : ℂ × ℂ) = b • ((0,1) : ℂ × ℂ) by simp, map_smul, hl, smul_eq_mul] at hb
    have := (mul_eq_zero.mp (show b*(1-d) = 0 by linear_combination hb)).resolve_right
      (sub_ne_zero.mpr nd.symm)
    simp [this]
  let E : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    ContinuousLinearEquiv.ofBijective A hk (LinearMap.ker_eq_bot_iff_range_eq_top.mp hk)
  let H (p : ℂ × ℂ) := (p.1, p.2 - φ p.1 p.2)
  have hd : HasStrictFDerivAt H (E : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (w,y) :=
    hasStrictFDerivAt_fst.prodMk (hasStrictFDerivAt_snd.sub h.hasStrictFDerivAt)
  let G := hd.localInverse H E (w,y)
  have e : H (w,y) = (w,0) := by simp [H,fix]
  have hi : G (w,0) = (w,y) := e ▸ hd.localInverse_apply_image
  have dg : DifferentiableAt ℂ G (w,0) := e ▸ hd.to_localInverse.hasFDerivAt.differentiableAt
  have du : DifferentiableAt ℂ (fun u : ℂ => (u,(0:ℂ))) w :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  refine ⟨fun u => (G (u,0)).2, congrArg Prod.snd hi, (dg.comp w du).snd, ?_, ?_⟩
  · have inv : ∀ᶠ q in 𝓝 (w,(0:ℂ)), H (G q) = q := e ▸ hd.eventually_right_inverse
    filter_upwards [du.continuousAt.eventually inv] with u hu
    change ((G (u,0)).1, (G (u,0)).2 - φ (G (u,0)).1 (G (u,0)).2) = (u,0) at hu
    obtain ⟨a,b⟩ := Prod.mk.inj hu
    rw [a] at b
    exact (sub_eq_zero.mp b).symm
  · filter_upwards [hd.eventually_left_inverse] with p hp hf
    have eq : G (H p) = p := hp
    rw [show H p = (p.1,0) by simp [H,hf]] at eq
    exact congrArg Prod.snd eq

end KimPark.Sharp
