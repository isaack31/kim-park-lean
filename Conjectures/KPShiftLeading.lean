import Conjectures.KPWeightShift

/-! A lower affine envelope for the signed leading contribution. Keep
only j=0,1 for n=0. For n>0 bound y^j by y for every j≥1. -/
noncomputable section
namespace KimPark.Sharp
open Real
set_option maxHeartbeats 1300000

def front (b t : Weights) (y : ℝ) (i : Idx) :=
  if i.1 = 0 then
    if i.2 = 0 then b.p i else if i.2 = 1 then b.p i*y else 0
  else -((i.1:ℝ)+1)*t.p i*(if i.2 = 0 then 1 else y)

def FrontPositive (b t : Weights) (y : ℝ) :=
  ∃ l, HasSum (front b t y) l ∧ 0 < l

lemma front_weighted {b t e s : Weights} {h : ℝ} (p : 0 ≤ h)
    (lo : ∀ i, b.p i ≤ e.p i) (hi : ∀ i, e.p i ≤ t.p i)
    (d : Down s e h) (i : Idx) :
    front b t (exp (-h)) i ≤ s.p i * bottomWeight i := by
  by_cases n : i.1 = 0
  · simp only [front,n,if_true,bottomWeight,mul_one]
    by_cases j : i.2 = 0
    · simp [j,d i,lo i]
    by_cases k : i.2 = 1
    · simpa [j,k,d i] using mul_le_mul_of_nonneg_right (lo i) (exp_pos (-h)).le
    · simpa [j,k] using s.nonneg i
  · simp only [front,n,if_false,bottomWeight]
    rw [mul_assoc,mul_comm (s.p i)]
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (by positivity))
    rw [d i]
    split
    · rename_i j
      simpa [j] using hi i
    · rename_i j
      have u : (1:ℝ) ≤ i.2 := by exact_mod_cast (show 1 ≤ i.2 by omega)
      exact mul_le_mul (hi i) (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le (t.nonneg i)

lemma leading_positive {b t e s : Weights} {h z W : ℝ} (p : 0 ≤ h)
    (lo : ∀ i, b.p i ≤ e.p i) (hi : ∀ i, e.p i ≤ t.p i)
    (d : Down s e h) (w : HasSum (fun i => t.p i*i.1) W)
    (a : FrontPositive b t z) (c : FrontPositive b t 1) (hz : z < 1)
    (y : z ≤ exp (-h)) :
    ∃ l, HasSum (fun i => s.p i * bottomWeight i) l ∧ 0 < l := by
  obtain ⟨A,u,pa⟩ := a
  obtain ⟨C,v,pc⟩ := c
  have sm : Summable (fun i => s.p i * bottomWeight i) := by
    refine Summable.of_norm_bounded (w.add t.mass).summable ?_
    intro i
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (s.nonneg i)]
    have cap : |bottomWeight i| ≤ (i.1:ℝ)+1 := by
      unfold bottomWeight
      split
      · simp
      · rw [abs_neg,abs_of_nonneg (by positivity)]
    exact (mul_le_mul ((d.mono p i).trans (hi i)) cap (abs_nonneg _) (t.nonneg i)).trans_eq
      (by ring)
  refine ⟨_,sm.hasSum,?_⟩
  let r := exp (-h)
  have hy : r ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hh : 0 < A*(1-r)+C*(r-z) := by
    rcases hy.eq_or_lt with he|hl
    · rw [he]; nlinarith
    · exact add_pos_of_pos_of_nonneg (mul_pos pa (by linarith))
        (mul_nonneg pc.le (sub_nonneg.mpr y))
  apply pos_of_mul_pos_left (lt_of_lt_of_le hh ?_) (sub_nonneg.mpr hz.le)
  refine hasSum_le ?_ ((u.mul_right (1-r)).add (v.mul_right (r-z)))
    (sm.hasSum.mul_right (1-z))
  intro i
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (front_weighted p lo hi d i) (sub_nonneg.mpr hz.le))
  unfold front r
  split_ifs <;> ring

lemma pair_positive {b e s : Weights} {h L : ℝ}
    (q : h ≤ 0.021) (lo : ∀ i, b.p i ≤ e.p i) (d : Down s e h)
    (u : HasSum (fun i => b.p i * firstTwo i) L) (l : 0.205 ≤ L) :
    ∃ v, HasSum (fun i => s.p i * firstTwo i) v ∧ 0.2 ≤ v := by
  have sm : Summable (fun i => s.p i * firstTwo i) := by
    refine Summable.of_nonneg_of_le ?_ ?_ s.mass.summable
    · intro i
      unfold firstTwo
      have := s.nonneg i
      split <;> positivity
    · intro i
      unfold firstTwo
      split <;> simp [s.nonneg i]
  refine ⟨_,sm.hasSum,le_trans (show 0.2 ≤ L * 0.979 by linarith)
    (hasSum_le ?_ (u.mul_right _) sm.hasSum)⟩
  intro i
  unfold firstTwo
  split
  · rename_i a
    have j : (i.2:ℝ) ≤ 1 := by exact_mod_cast a.2
    rw [d i,mul_one,mul_one]
    exact mul_le_mul (lo i) (by nlinarith [add_one_le_exp (-(i.2:ℝ)*h)])
      (by norm_num) (e.nonneg i)
  · simp

end KimPark.Sharp
