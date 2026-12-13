import Conjectures.KPBoxTests
import Conjectures.KPRowOrder

/-! Move the moment comparisons to opposite corners of the rational
box. The four side tests use only values and slopes at explicit points.
No critical parameter or continuum of intermediate arguments is needed. -/
noncomputable section
namespace KimPark.Sharp
open Real Set Cert
set_option maxHeartbeats 1500000

/-- The needed estimates compare the lower inner and outer rows B,L
to the upper outer row T and its radial extension by a factor 1.01. -/
structure FiniteTests (m : ℕ) (a b c d : ℝ) : Prop extends BoxTests m a b c d where
  floor : 0.25 ≤ exp (-0.65-d)
  estimates : ∀ B L T : Weights, AtRow m a c B → AtRow m (a*1.018) c L →
    AtRow m (b*1.018) d T → Scales m (b*1.018) d T grow →
    (∀ i, L.p i ≤ T.p i) → EndpointBounds B T c L 0.25

theorem FiniteTests.located {m : ℕ} {a b c d : ℝ} (h : FiniteTests m a b c d) :
    ∃ r ∈ Icc a b, ∃ η ∈ Icc c d, ∃ u v,
      AtRow m r η u ∧ AtRow m (r*1.018) η v ∧ Corners u v η := by
  obtain ⟨r,hr,η,hη,f,g⟩ := h.toBoxTests.critical
  have p := h.positive.trans_le hr.1
  have q := hr.2.trans h.small
  obtain ⟨T,t,ext⟩ := outer_sample (y := d) m
    (show 0 < b*1.018 by linarith [h.positive,h.order]) (by unfold grow; linarith [h.small])
  obtain ⟨v,vrow,vhi⟩ := t.smaller (show 0 < r*1.018 by positivity) (by linarith [hr.2]) hη.2
  obtain ⟨L,l,vlow⟩ := vrow.smaller (show 0 < a*1.018 by linarith [h.positive])
    (by linarith [hr.1]) hη.1
  obtain ⟨u,urow,z⟩ := vrow.inner p
  obtain ⟨B,brow,base⟩ := l.inner h.positive
  have e := urow.gen.values p q
  refine ⟨r,hr,η,hη,u,v,urow,vrow,?_,z,
    sub_eq_zero.mp (e.1.symm.trans f),sub_eq_zero.mp (e.2.symm.trans g)⟩
  have cmp := h.estimates B L T brow l t ext (fun i => (vlow i).trans (vhi i))
  have ulow (i : Idx) : B.p i ≤ u.p i := by
    rw [base i,z i]
    exact mul_le_mul_of_nonneg_right (vlow i) (exp_pos _).le
  have bz := moments_mono ulow
  have vz := moments_mono vhi
  obtain ⟨W,w,wh⟩ := cmp.radial
  have front {y : ℝ} (yl : 0.25 ≤ y) (yh : y ≤ 1) : FrontPositive u v y :=
    front_transfer ulow vhi (z.upper (left_mem_Icc.mpr width_pos.le)) w
      cmp.frontLo cmp.frontHi (by norm_num) (by norm_num) yl yh
  refine ⟨vz.1.trans (cmp.mass.trans (by linarith [hη.1])),vz.2.1.trans cmp.slope,
    cmp.lower.trans bz.2.2.1,vz.2.2.1.trans cmp.upper,?_,?_,?_,?_,?_,?_,
    front (h.floor.trans (exp_le_exp.mpr (by linarith [hη.2])))
      (exp_le_one_iff.mpr (by linarith [hη.1,h.low])),
    front (by norm_num) le_rfl⟩
  · linarith [vz.2.2.2.1,cmp.third,bz.2.2.1]
  · linarith [vz.2.2.2.2,cmp.fourth,bz.2.2.1]
  · obtain ⟨x,hx,le⟩ := bounded_mass (g := fun i => v.p i*i.1) w
      (fun i => mul_nonneg (v.nonneg i) (by positivity))
      (fun i => mul_le_mul_of_nonneg_right (vhi i) (by positivity))
    exact ⟨x,hx,le.trans wh⟩
  · obtain ⟨V,f,q⟩ := cmp.mixed
    obtain ⟨x,hx,le⟩ := bounded_mass (g := fun i => v.p i*i.2*i.1) f
      (fun i => by have := v.nonneg i; positivity) (fun i =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (vhi i)
          (by positivity)) (by positivity))
    exact ⟨x,hx,le.trans q⟩
  · obtain ⟨l,f,q⟩ := cmp.square
    obtain ⟨x,hx,_⟩ := bounded_mass (g := fun i => if i.1 = 0 then v.p i*(i.2:ℝ)^2 else 0)
      v.m2 (fun i => by have := v.nonneg i; dsimp only; split <;> positivity)
      (fun i => by have := v.nonneg i; dsimp only; split <;> first | exact le_rfl | positivity)
    refine ⟨x,hx,(mul_le_mul_of_nonneg_left vz.2.2.1 (by norm_num :
      (0:ℝ) ≤ 0.957)).trans (q.trans (hasSum_le ?_ f hx))⟩
    intro i
    split
    · exact mul_le_mul_of_nonneg_right (vlow i) (by positivity)
    · exact le_rfl
  · obtain ⟨l,f,q⟩ := cmp.pair
    obtain ⟨x,hx,_⟩ := bounded_mass (g := fun i => u.p i*firstTwo i)
      u.mass (fun i => by have := u.nonneg i; dsimp only; unfold firstTwo; split <;> positivity)
      (fun i => by dsimp only; unfold firstTwo; split <;> simp [u.nonneg i])
    exact ⟨x,hx,q.trans (hasSum_le (fun i =>
      mul_le_mul_of_nonneg_right (ulow i) (by unfold firstTwo; split <;> norm_num)) f hx)⟩

theorem FiniteTests.corners {m : ℕ} {a b c d : ℝ} (h : FiniteTests m a b c d) :
    ∃ r η, CornerData m r η := by
  obtain ⟨r,_,η,hη,u,v,base,outer,corners⟩ := h.located
  exact ⟨r,η,base.pos,base.small,h.low.trans hη.1,hη.2.trans h.high,u,v,outer.outer,corners⟩

end KimPark.Sharp
