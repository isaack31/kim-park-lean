import Conjectures.KPImplicit

/-! Continuation on a half-strip by compactness, including both limiting
rays. No simplicity hypothesis is imposed on the limiting rays here. -/
noncomputable section
namespace KimPark.Sharp
open Set Topology Filter

theorem closedProjection {S K : Set ℂ} {φ : ℂ → ℂ → ℂ}
    (hs : IsCompact S) (hk : IsCompact K)
    (hc : ContinuousOn (Function.uncurry φ) (S ×ˢ K)) :
    IsClosed {w | w ∈ S ∧ ∃ y ∈ K, φ w y = y} := by
  let R := {p : ℂ × ℂ | p ∈ S ×ˢ K ∧ φ p.1 p.2 = p.2}
  have c : IsCompact R := (hs.prod hk).of_isClosed_subset
    ((hs.prod hk).isClosed.isClosed_eq hc continuous_snd.continuousOn) (fun _ h => h.1)
  have he : {w | w ∈ S ∧ ∃ y ∈ K, φ w y = y} = Prod.fst '' R := by
    ext w
    constructor
    · rintro ⟨hw,y,hy,he⟩
      exact ⟨(w,y),⟨⟨hw,hy⟩,he⟩,rfl⟩
    · rintro ⟨⟨u,y⟩,⟨⟨hw,hy⟩,he⟩,rfl⟩
      exact ⟨hw,y,hy,he⟩
  rw [he]
  exact (c.image continuous_fst).isClosed

theorem rootPropagation {S T K : Set ℂ} {φ : ℂ → ℂ → ℂ}
    (hs : IsCompact S) (hk : IsCompact K) (conn : IsPreconnected T) (cl : closure T = S)
    (ha : ∀ w ∈ S, ∀ y ∈ K, AnalyticAt ℂ (Function.uncurry φ) (w,y))
    (start : ∃ w ∈ T, ∃ y ∈ K, φ w y = y)
    (reg : ∀ w ∈ T, ∀ y ∈ K, φ w y = y → y ∈ interior K ∧ deriv (φ w) y ≠ 1) :
    ∀ w ∈ S, ∃ y ∈ K, φ w y = y := by
  have sub : T ⊆ S := cl ▸ subset_closure
  let B := {w | ∃ y ∈ K, φ w y = y}
  have hc : IsClosed (S ∩ B) := closedProjection hs hk (by
    rintro ⟨w,y⟩ ⟨hw,hy⟩
    exact (ha w hw y hy).continuousAt.continuousWithinAt)
  have op : ∀ w ∈ T, w ∈ B → w ∈ interior B := by
    rintro w hw ⟨y,hy,he⟩
    obtain ⟨i,d⟩ := reg w hw y hy he
    have H := ha w (sub hw) y hy
    have D : DifferentiableAt ℂ (φ w) y :=
      H.differentiableAt.comp y ((differentiableAt_const w).prodMk differentiableAt_id)
    obtain ⟨g,e,dg,hg,_⟩ := localRoot H D.hasDerivAt d he
    have hgk : ∀ᶠ u in 𝓝 w, g u ∈ K :=
      dg.continuousAt.preimage_mem_nhds (by rw [e]; exact mem_interior_iff_mem_nhds.mp i)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hgk,hg] with u hu eu
    exact ⟨g u,hu,eu⟩
  have inside : T ⊆ S ∩ B := by
    intro w hw
    by_contra hn
    obtain ⟨u,hu,hy⟩ := start
    obtain ⟨x,hx,hi,hb⟩ := conn (interior B) (S ∩ B)ᶜ isOpen_interior hc.isOpen_compl
      (fun z hz => or_iff_not_imp_right.mpr (fun k => op z hz (not_not.mp k).2))
      ⟨u,hu,op u hu hy⟩ ⟨w,hw,hn⟩
    exact hb ⟨sub hx,interior_subset hi⟩
  have h := closure_minimal inside hc
  rw [cl] at h
  exact fun _ hw => (h hw).2

theorem rootContinuous {S K : Set ℂ} {φ : ℂ → ℂ → ℂ} {g : ℂ → ℂ}
    (hs : IsCompact S) (hk : IsCompact K)
    (hc : ContinuousOn (Function.uncurry φ) (S ×ˢ K))
    (root : ∀ w ∈ S, g w ∈ K ∧ φ w (g w) = g w)
    (unique : ∀ w ∈ S, ∀ y ∈ K, φ w y = y → g w = y) :
    ContinuousOn g S := by
  rw [continuousOn_iff_isClosed]
  intro V hV
  refine ⟨_,closedProjection hs (hk.inter_right hV) (φ := φ)
    (hc.mono fun _ h => ⟨h.1,h.2.1⟩),?_⟩
  ext w
  constructor
  · rintro ⟨hv,hw⟩
    exact ⟨⟨hw,g w,⟨(root w hw).1,hv⟩,(root w hw).2⟩,hw⟩
  · rintro ⟨⟨hw,y,⟨hy,hv⟩,e⟩,_⟩
    exact ⟨show g w ∈ V from (unique w hw y hy e).symm ▸ hv,hw⟩

theorem rootDifferentiable {S : Set ℂ} {φ : ℂ → ℂ → ℂ} {g : ℂ → ℂ}
    (cont : ContinuousOn g S) (fix : ∀ w ∈ S, φ w (g w) = g w)
    {w : ℂ} (hw : w ∈ interior S)
    (ha : AnalyticAt ℂ (Function.uncurry φ) (w,g w))
    (hs : deriv (φ w) (g w) ≠ 1) : DifferentiableAt ℂ g w := by
  have D : DifferentiableAt ℂ (φ w) (g w) :=
    ha.differentiableAt.comp _ ((differentiableAt_const w).prodMk differentiableAt_id)
  obtain ⟨f,_,df,_,loc⟩ := localRoot ha D.hasDerivAt hs (fix w (interior_subset hw))
  have nh := mem_interior_iff_mem_nhds.mp hw
  have t : ContinuousAt (fun z => (z,g z)) w := continuousAt_id.prodMk_nhds
    (cont.continuousAt nh)
  apply df.congr_of_eventuallyEq
  filter_upwards [t.eventually loc,nh] with z hz h
  exact (hz (fix z h)).symm

end KimPark.Sharp
