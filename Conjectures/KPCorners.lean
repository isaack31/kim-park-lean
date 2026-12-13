import Conjectures.KPVerticalBounds
import Conjectures.KPShiftRadius
import Conjectures.KPShiftLeading
import Conjectures.KPMomentData

/-! A single positive expansion at the outer corner and finitely many
moment tests at the two radii suffice for the whole real rectangle.
The arrays b and t are the rows at (0,η) and (width,η), respectively. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
set_option maxHeartbeats 1500000

/-- For a box estimate the leading coefficient is taken at the lower
outer corner and the front is tested at a common lower height. -/
structure EndpointBounds (b t : Weights) (η : ℝ) (L : Weights := t)
    (z : ℝ := exp (-0.65-η)) : Prop where
  mass : t.M ≤ η+0.77*0.018
  slope : t.d₁ ≤ 1+1.11*0.018
  lower : 2.43 ≤ b.d₂
  upper : t.d₂ ≤ 3
  third : t.d₃ ≤ 3.53*b.d₂
  fourth : t.d₄ ≤ 16*b.d₂
  radial : ∃ W, HasSum (fun i => t.p i*i.1) W ∧ W ≤ 0.16
  mixed : ∃ V, HasSum (fun i => t.p i*i.2*i.1) V ∧ V ≤ 0.14
  square : ∃ l, HasSum (fun i => if i.1 = 0 then L.p i*(i.2:ℝ)^2 else 0) l ∧
    0.957*t.d₂ ≤ l
  pair : ∃ L, HasSum (fun i => b.p i * firstTwo i) L ∧ 0.205 ≤ L
  frontLo : FrontPositive b t z
  frontHi : FrontPositive b t 1

structure Corners (b t : Weights) (η : ℝ) : Prop extends EndpointBounds b t η where
  base : Along b t 0
  critical : b.M = η
  tangent : b.d₁ = 1

structure CornerData (m : ℕ) (r η : ℝ) : Prop where
  positive : 0 < r
  small : r ≤ 0.25
  low : 0.59 ≤ η
  high : η ≤ 0.622
  coefficients : ∃ b t : Weights, Generates m r width η t ∧ Corners b t η

namespace Corners
variable {b t e s : Weights} {η x : ℝ} (c : Corners b t η)
  (d : Along e t x) (h : x ∈ Icc 0 width)
include c d h

lemma inner_le (i : Idx) : b.p i ≤ e.p i :=
  (le_mul_of_one_le_right (b.nonneg i) (one_le_exp h.1)).trans (d.lower h c.base i)

lemma interpolate (l : 0.59 ≤ η) :
    η+0.55*excess x ≤ e.M ∧ e.M ≤ η+0.77*excess x ∧
    1+excess x ≤ e.d₁ ∧ e.d₁ ≤ 1+1.11*excess x ∧
    2.43 ≤ e.d₂ ∧ e.d₂ ≤ 3 ∧ e.d₃ ≤ 3.53*e.d₂ ∧ e.d₄ ≤ 16*e.d₂ := by
  obtain ⟨m,n,u,v⟩ := d.interpolate h c.base
  rw [c.critical] at m u
  rw [c.tangent] at n v
  have p := (excess_range h).1
  have z := moments_mono (c.inner_le d h)
  have w := moments_mono (d.upper h)
  refine ⟨?_,?_,?_,?_,c.lower.trans z.2.2.1,w.2.2.1.trans c.upper,?_,?_⟩
  · rw [show exp x = 1+excess x by unfold excess; ring] at m
    nlinarith
  · linarith [mul_le_mul_of_nonneg_right c.mass p]
  · unfold excess
    linarith
  · linarith [mul_le_mul_of_nonneg_right c.slope p]
  · linarith [w.2.2.2.1,z.2.2.1,c.third]
  · linarith [w.2.2.2.2,z.2.2.1,c.fourth]

lemma edge (l : 0.59 ≤ η) {a : ℝ} (u : Down s e (η-a)) (eq : a = η) :
    1+excess x ≤ s.d₁ ∧ s.d₂ ≤ 3 ∧ s.d₃ ≤ 3.53*s.d₂ ∧
    (∃ W, HasSum (fun i => s.p i*i.1) W ∧ W ≤ 0.16) ∧
    (∃ l, HasSum (fun i => if i.1 = 0 then s.p i*(i.2:ℝ)^2 else 0) l ∧
      0.957*s.d₂ ≤ l) := by
  subst a
  have f : s.p = e.p := funext fun i => by simp [u i]
  obtain ⟨_,_,a,_,_,a2,a3,_⟩ := c.interpolate d h l
  have eq1 : s.d₁ = e.d₁ := s.m1.unique (by rw [f]; exact e.m1)
  have eq2 : s.d₂ = e.d₂ := s.m2.unique (by rw [f]; exact e.m2)
  have eq3 : s.d₃ = e.d₃ := s.m3.unique (by rw [f]; exact e.m3)
  rw [eq1,eq2,eq3,f]
  obtain ⟨W,w,cap⟩ := c.radial
  obtain ⟨r,z,le⟩ := c.square
  obtain ⟨w',f',cap'⟩ := bounded_mass (g := fun i => e.p i*i.1) w
    (fun i => mul_nonneg (e.nonneg i) (by positivity))
    (fun i => mul_le_mul_of_nonneg_right (d.upper h i) (by positivity))
  exact ⟨a,a2,a3,⟨w',f',cap'.trans cap⟩,d.leading_square h z le⟩

end Corners
end KimPark.Sharp
