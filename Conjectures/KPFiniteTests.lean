import Conjectures.KPBoxTests
import Conjectures.KPRowOrder

/-! Move the moment comparisons to opposite corners of the rational
box. The four side tests use only values and slopes at explicit points.
No critical parameter or continuum of intermediate arguments is needed. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
set_option maxHeartbeats 1500000

/-- B is the lower inner row. L and T are the lower and upper outer rows. -/
structure Opposite (B L T : Weights) (c : ℝ) : Prop where
  mass : T.M ≤ c+0.77*0.018
  slope : T.d₁ ≤ 1+1.11*0.018
  lower : 2.43 ≤ B.d₂
  upper : T.d₂ ≤ 3
  third : T.d₃ ≤ 3.53*B.d₂
  fourth : T.d₄ ≤ 16*B.d₂
  radial : ∃ W, HasSum (fun i => T.p i*i.1) W ∧ W ≤ 0.16
  mixed : ∃ V, HasSum (fun i => T.p i*i.2*i.1) V ∧ V ≤ 0.14
  square : ∃ l, HasSum (fun i => if i.1 = 0 then L.p i*(i.2:ℝ)^2 else 0) l ∧
    0.957*T.d₂ ≤ l
  pair : ∃ l, HasSum (fun i => B.p i * firstTwo i) l ∧ 0.205 ≤ l
  frontLo : FrontPositive B T 0.25
  frontHi : FrontPositive B T 1

structure FiniteTests (m : ℕ) (a b c d : ℝ) : Prop where
  positive : 0 < a
  order : a < b
  small : b ≤ 0.243
  low : 0.59 ≤ c
  heights : c < d
  high : d ≤ 0.622
  floor : 0.25 ≤ exp (-0.65-d)
  left : defect m a c < 0
  tangent : 0 < defect m b c + (d-c)*min 0 (gradient m b c)
  lower_side : gradient m b c < 0
  upper_side : 0 < gradient m a d
  estimates : ∀ B L T : Weights,
    Supported m a c L → Along B L 0 → Supported m b d T → Opposite B L T c

theorem FiniteTests.box {m : ℕ} {a b c d : ℝ} (h : FiniteTests m a b c d) :
    BoxTests m a b c d := by
  refine ⟨h.positive,h.order,h.small,h.low,h.heights,h.high,h.left,h.tangent,
    h.lower_side,h.upper_side,?_⟩
  intro r hr η hη u v g z cap
  obtain ⟨B,L,l,base,lcap⟩ := positive_rows m h.positive.le (h.order.le.trans h.small) c
  obtain ⟨_,T,t,_,tcap⟩ := positive_rows m (h.positive.trans h.order).le h.small d
  have cmp := h.estimates B L T ⟨l,lcap⟩ base ⟨t,tcap⟩
  have s : Supported m r η v := ⟨g,cap⟩
  have vlow := Supported.mono (show Supported m a c L from ⟨l,lcap⟩) s h.positive hr.1 hη.1
  have vhi := s.mono (show Supported m b d T from ⟨t,tcap⟩)
    (h.positive.trans_le hr.1) hr.2 hη.2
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

end KimPark.Sharp
