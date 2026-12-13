import Conjectures.KPCorners

/-! Transfer the two front inequalities to all intermediate rows and heights. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
set_option maxHeartbeats 1500000

lemma front_transfer {b t u v : Weights} {W z y : ℝ}
    (lo : ∀ i, b.p i ≤ u.p i) (hi : ∀ i, v.p i ≤ t.p i) (mid : ∀ i, u.p i ≤ v.p i)
    (w : HasSum (fun i => t.p i*i.1) W)
    (a : FrontPositive b t z) (c : FrontPositive b t 1) (pz : 0 < z)
    (hz : z < 1) (yl : z ≤ y) (yh : y ≤ 1) : FrontPositive u v y := by
  obtain ⟨A,sa,pa⟩ := a
  obtain ⟨C,sc,pc⟩ := c
  have py := pz.trans_le yl
  have le (i : Idx) : front b t y i ≤ front u v y i := by
    unfold front
    by_cases h : i.1 = 0
    · simp only [h,if_true]
      split
      · exact lo i
      · split
        · exact mul_le_mul_of_nonneg_right (lo i) py.le
        · exact le_rfl
    · simp only [h,if_false]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonpos_left (hi i) (neg_nonpos.mpr (by positivity)))
        (by split <;> positivity)
  have sm : Summable (front u v y) := by
    refine Summable.of_norm_bounded (w.add t.mass).summable ?_
    intro i
    rw [Real.norm_eq_abs]
    have hh := (mid i).trans (hi i)
    have hn := t.nonneg i
    have vp := v.nonneg i
    have up := u.nonneg i
    have nn := Nat.cast_nonneg (α := ℝ) i.1
    unfold front
    split
    · split
      · rw [abs_of_nonneg up]; nlinarith
      · split
        · rw [abs_of_nonneg (by positivity)]; nlinarith
        · rw [abs_zero]; positivity
    · rw [neg_mul,neg_mul,abs_neg,abs_of_nonneg (by split <;> positivity)]
      refine le_trans (mul_le_of_le_one_right (by positivity) (by split <;> linarith)) ?_
      nlinarith [hi i]
  refine ⟨_,sm.hasSum,?_⟩
  have hh : 0 < A*(1-y)+C*(y-z) := by
    rcases yh.eq_or_lt with he|hl
    · rw [he]; nlinarith
    · exact add_pos_of_pos_of_nonneg (mul_pos pa (by linarith))
        (mul_nonneg pc.le (sub_nonneg.mpr yl))
  apply pos_of_mul_pos_left (lt_of_lt_of_le hh ?_) (sub_nonneg.mpr hz.le)
  refine hasSum_le ?_ ((sa.mul_right (1-y)).add (sc.mul_right (y-z)))
    (sm.hasSum.mul_right (1-z))
  intro i
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le i) (sub_nonneg.mpr hz.le))
  unfold front
  split_ifs <;> ring

end KimPark.Sharp
