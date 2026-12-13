import Conjectures.KPUniqueWeights

/-! A zero minimum in a compact rectangle. Maximize the first coordinate
of a nonpositive point. The endpoint slopes force its height to be interior. -/
noncomputable section
namespace KimPark.Sharp
open Real Set Filter Topology
set_option maxHeartbeats 1500000

theorem box_minimum {f g : ℝ → ℝ → ℝ} {a b c d : ℝ} (ab : a < b) (cd : c < d)
    (cont : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, ContinuousAt (Function.uncurry f) (x,y))
    (diff : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (f x) (g x y) y)
    (left : f a c < 0) (right : ∀ y ∈ Icc c d, 0 < f b y)
    (low : ∀ x ∈ Icc a b, g x c < 0) (high : ∀ x ∈ Icc a b, 0 < g x d) :
    ∃ x ∈ Icc a b, ∃ y ∈ Icc c d, f x y = 0 ∧ g x y = 0 := by
  let B := Icc a b ×ˢ Icc c d
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hc : Continuous (B.restrict (Function.uncurry f)) :=
    continuousOn_iff_continuous_restrict.mp (fun ⟨x,y⟩ h =>
      (cont x h.1 y h.2).continuousWithinAt)
  let A := {z : B | f z.val.1 z.val.2 ≤ 0}
  have compact : IsCompact A := (isClosed_le hc (continuous_const (y := 0))).isCompact
  have ne : A.Nonempty :=
    ⟨⟨(a,c),⟨left_mem_Icc.mpr ab.le,left_mem_Icc.mpr cd.le⟩⟩,left.le⟩
  obtain ⟨⟨⟨x,y⟩,hx,hy⟩,hxy,maxi⟩ := compact.exists_isMaxOn ne
    (f := fun z : B => z.val.1) (by fun_prop)
  change f x y ≤ 0 at hxy
  have lt : x < b := hx.2.lt_of_ne (by rintro rfl; exact (right y hy).not_ge hxy)
  have min0 (z : ℝ) (hz : z ∈ Icc c d) : 0 ≤ f x z := by
    by_contra! h
    have e : ContinuousAt (fun t => f t z) x :=
      (cont x hx z hz).comp (f := fun t => (t,z)) (by fun_prop)
    have h' : ∀ᶠ t in 𝓝[>] x, f t z < 0 := e.continuousWithinAt.eventually (gt_mem_nhds h)
    obtain ⟨t,ht,u⟩ := (h'.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT lt))).exists
    have le : t ≤ x := maxi (a := ⟨(t,z),⟨⟨hx.1.trans u.1.le,u.2⟩,hz⟩⟩) ht.le
    exact (not_le_of_gt u.1) le
  have eq := hxy.antisymm (min0 y hy)
  have m : IsMinOn (f x) (Icc c d) y := fun z hz => eq.trans_le (min0 z hz)
  have hd := diff x hx y hy
  have l : c < y := by
    apply hy.1.lt_of_ne
    rintro rfl
    have t := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE c)
    have u : 0 ≤ g x c := by
      apply ge_of_tendsto t
      filter_upwards [Ioc_mem_nhdsGT cd] with z hz
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (m ⟨hz.1.le,hz.2⟩)) (sub_nonneg.mpr hz.1.le)
    exact (low x hx).not_ge u
  have r : y < d := by
    apply hy.2.lt_of_ne
    rintro rfl
    have t := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE y)
    have u : g x y ≤ 0 := by
      apply le_of_tendsto t
      filter_upwards [Ico_mem_nhdsLT cd] with z hz
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (m ⟨hz.1,hz.2.le⟩))
        (sub_nonpos.mpr hz.2.le)
    exact (high x hx).not_ge u
  exact ⟨x,hx,y,hy,eq,(m.isLocalMin (Icc_mem_nhds l r)).hasDerivAt_eq_zero hd⟩

end KimPark.Sharp
