import Conjectures.KPCriticalMap
import Conjectures.KPRounding
import Conjectures.KPEndpointExp

/-! Existence of an unrestricted critical point in the numerical box.
The tests involve only powers of order at least two, where convergence
was proved independently. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
set_option maxHeartbeats 1800000

namespace Grid

lemma left_test :
    0.59023745427 < height 0.23868564645 ∧ crossing 0.23868564645 < 1 := by
  have u := enclosure group_cap packed_groups (a := 23868564645) (by norm_num [den]) uLeft
  have s := enclosure tail_cap packed_tail (a := 23868564645) (by norm_num [den]) sLeft
  rw [show (↑(23868564645:ℕ):ℝ)/den = 0.23868564645 by norm_num [den]] at u s
  have hu : gap (height 0.23868564645) = cycleSum groups 0.23868564645 := root_eq _
  unfold scale at u s
  constructor
  · apply gap_strict.lt_iff_lt.mp
    rw [hu]
    unfold gap
    linarith [u.1,negLo]
  have a : height 0.23868564645 < 0.590237454281 := by
    apply gap_strict.lt_iff_lt.mp
    rw [hu]
    unfold gap
    linarith [u.2,negA]
  have e := (exp_le_exp.mpr a.le).trans posA
  have t := (exp_le_exp.mpr (show exp (height 0.23868564645) - 1 +
    cycleSum (KPLower.tail forest) 0.23868564645 ≤ 0.84237042531167 by
      linarith [s.2])).trans expA
  unfold crossing
  exact lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left e (by norm_num :
    (0:ℝ) ≤ 0.23868564645)) t (exp_pos _).le (by norm_num)) (by norm_num)

lemma right_test :
    height 0.23868564646 < 0.59023745430 ∧ 1 < crossing 0.23868564646 := by
  have u := enclosure group_cap packed_groups (a := 23868564646) (by norm_num [den]) uRight
  have s := enclosure tail_cap packed_tail (a := 23868564646) (by norm_num [den]) sRight
  rw [show (↑(23868564646:ℕ):ℝ)/den = 0.23868564646 by norm_num [den]] at u s
  have hu : gap (height 0.23868564646) = cycleSum groups 0.23868564646 := root_eq _
  unfold scale at u s
  constructor
  · apply gap_strict.lt_iff_lt.mp
    rw [hu]
    unfold gap
    linarith [u.2,negHi]
  have a : 0.590237454283 < height 0.23868564646 := by
    apply gap_strict.lt_iff_lt.mp
    rw [hu]
    unfold gap
    linarith [u.1,negB]
  have e := posB.trans (exp_le_exp.mpr a.le)
  have t := expB.trans (exp_le_exp.mpr (show 0.84237042531911 ≤ exp (height 0.23868564646)
    - 1 + cycleSum (KPLower.tail forest) 0.23868564646 by linarith [s.1]))
  unfold crossing
  exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 0.23868564646 * 1.80441683103612 *
    2.3218642645921) (mul_le_mul (mul_le_mul_of_nonneg_left e (by norm_num)) t
      (by norm_num) (by positivity))

end Grid

open Grid in
theorem certified_point : ∃ ρ ξ : ℝ, Bracket ρ ξ ∧ ScalarCritical ρ ξ := by
  have ha : (0.23868564645:ℝ) ∈ Icc 0 0.25 := by constructor <;> norm_num
  have hb : (0.23868564646:ℝ) ∈ Icc 0 0.25 := by constructor <;> norm_num
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc (by norm_num : (0.23868564645:ℝ) ≤ 0.23868564646)
    (crossing_cont.mono (Icc_subset_Icc ha.1 hb.2)) (show (1:ℝ) ∈ _ from
      ⟨left_test.2.le,right_test.2.le⟩)
  have h : x ∈ Icc 0 0.25 := ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩
  have lo : 0.23868564645 < x := hx.1.lt_of_ne (by
    rintro rfl
    exact left_test.2.ne e)
  have hi : x < 0.23868564646 := hx.2.lt_of_ne (by
    rintro rfl
    exact right_test.2.ne' e)
  refine ⟨x,height x,⟨lo,hi,?_,?_⟩,critical_of_crossing e⟩
  · exact left_test.1.trans_le (root_mono (cycle_mono group_cap ha h hx.1))
  · exact lt_of_le_of_lt (root_mono (cycle_mono group_cap h hb hx.2)) right_test.1

theorem certified_unrestricted :
    ∃ ρ ξ : ℝ, Bracket ρ ξ ∧ cycleSum groups ρ = ξ - exp (-ξ) ∧
      HasSum (fun j : ℕ => (groups j:ℝ)*ρ^(j+1)) (exp (-ξ)) := by
  obtain ⟨ρ,ξ,b,c⟩ := certified_point
  exact ⟨ρ,ξ,b,c.trees,c.tree_sum (by linarith [b.left]) (by linarith [b.right])
    (by linarith [b.lo])⟩

end KimPark.Sharp
