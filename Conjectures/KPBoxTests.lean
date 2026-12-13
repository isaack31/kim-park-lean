import Conjectures.KPBoxMinimum
import Conjectures.KPStationary

/-! A rectangle certificate needs only inequalities. The exact critical
equations and the interior witness follow by compactness. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
set_option maxHeartbeats 1500000

structure BoxTests (m : ℕ) (a b c d : ℝ) : Prop where
  positive : 0 < a
  order : a < b
  small : b ≤ 0.243
  low : 0.59 ≤ c
  heights : c < d
  high : d ≤ 0.622
  left : defect m a c < 0
  tangent : 0 < defect m b c + (d-c)*min 0 (gradient m b c)
  lower_side : gradient m b c < 0
  upper_side : 0 < gradient m a d
  estimates : ∀ r ∈ Icc a b, ∀ η ∈ Icc c d, ∀ u v : Weights,
    Generates m r width η v → Along u v 0 → (∀ i : Idx, m < i.2 → v.p i = 0) →
      EndpointBounds u v η

namespace BoxTests
variable {m : ℕ} {a b c d : ℝ} (h : BoxTests m a b c d)
include h

lemma critical : ∃ r ∈ Icc a b, ∃ η ∈ Icc c d,
    defect m r η = 0 ∧ gradient m r η = 0 := by
  have p := h.positive.trans h.order
  refine box_minimum h.order h.heights
    (fun s hs y _ => defect_cont m (h.positive.trans_le hs.1) (hs.2.trans h.small) y)
    (fun s hs y _ => defect_deriv m (h.positive.trans_le hs.1) (hs.2.trans h.small) y)
    h.left ?_ ?_ ?_
  · intro y hy
    refine h.tangent.trans_le (le_trans ?_ (supporting_line m p h.small hy.1))
    have cap := mul_le_mul_of_nonpos_right (sub_le_sub hy.2 (le_refl c))
      (min_le_left (0:ℝ) (gradient m b c))
    have bot := mul_le_mul_of_nonneg_left (min_le_right (0:ℝ) (gradient m b c))
      (sub_nonneg.mpr hy.1)
    exact add_le_add le_rfl (cap.trans bot)
  · intro x hx
    exact lt_of_le_of_lt (gradient_mono m (h.positive.trans_le hx.1) h.small hx.2 c)
      h.lower_side
  · intro x hx
    exact h.upper_side.trans_le (gradient_mono m h.positive (hx.2.trans h.small) hx.1 d)

theorem corner_tests : ∃ r η : ℝ, CornerTests m r η := by
  obtain ⟨r,hr,η,hη,f,g⟩ := h.critical
  have p := h.positive.trans_le hr.1
  have q := hr.2.trans h.small
  refine ⟨r,η,p,q,h.low.trans hη.1,hη.2.trans h.high,?_⟩
  intro u v gen z cap
  have du : Down u u (η-η) := by intro i; simp
  have e := (z.down_gen width_pos.le du le_rfl gen).values p q
  exact ⟨h.estimates r hr η hη u v gen z cap,z,sub_eq_zero.mp (e.1.symm.trans f),
    sub_eq_zero.mp (e.2.symm.trans g)⟩

end BoxTests
end KimPark.Sharp
