import Conjectures.KPSlice
import Conjectures.KPAuxSeries

/-! The singleton tree weight can be replaced by an arbitrary t. All
repeated tree weights converge independently of the singleton series. -/
noncomputable section
namespace KimPark.Sharp
open Real Finset KPLower
set_option maxHeartbeats 1300000

def treeWeights (b : ℕ → ℕ) (x t : ℝ) : ℕ → ℝ
  | 0 => t
  | k+1 => repetition b x k

lemma small_row_sum {v : ℕ → ℕ} (h : ∀ i, v i ≤ 8^i)
    {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) (k : ℕ) :
    Summable (row v (x^(k+2))) := by
  have a : 8*x^(k+2) < 1 := by
    have := pow_le_pow_of_le_one p (by linarith : x ≤ 1) (show 2 ≤ k+2 by omega)
    nlinarith
  refine Summable.of_nonneg_of_le (row_nn _ (by positivity)) ?_
    (summable_geometric_of_lt_one (by positivity) a)
  intro i
  rw [row,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i) (by positivity)

lemma repeat_inner {b : ℕ → ℕ} (h : ∀ j, b j ≤ 8^(j+1))
    {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) (k : ℕ) :
    HasSum (fun j : ℕ => (b j : ℝ)*(x^(j+1))^(k+2)) (repetition b x k) := by
  have cap (i : ℕ) : Z b i ≤ 8^i := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact h i
  apply Summable.hasSum
  have sm := (summable_nat_add_iff 1).mpr (small_row_sum cap p q k)
  apply sm.congr
  intro i
  simp only [row,Z,← pow_mul,Nat.mul_comm (k+2) (i+1)]

lemma repeat_sum {b : ℕ → ℕ} (h : ∀ j, b j ≤ 8^(j+1))
    {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) (k : ℕ) :
    HasSum (row (Z b) (x^(k+2))) (repetition b x k) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one,row,Z,Nat.cast_zero,zero_mul,sub_zero]
  apply (repeat_inner h p q k).congr_fun
  intro j
  rw [← pow_mul,← pow_mul,Nat.mul_comm]

lemma weights_sum {b : ℕ → ℕ} (h : ∀ j, b j ≤ 8^(j+1))
    {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) (t : ℝ) :
    Summable (treeWeights b x t) := by
  apply (summable_nat_add_iff 1).mp
  have hh (k : ℕ) : 0 ≤ repetition b x k :=
    tsum_nonneg fun _ => by positivity
  refine Summable.of_nonneg_of_le hh ?_
    ((summable_geometric_of_lt_one p (by linarith)).mul_left (repetition b x 0))
  intro k
  refine hasSum_le ?_ (repeat_inner h p q k) ((repeat_inner h p q 0).mul_right _)
  intro j
  rw [mul_assoc,← pow_mul,← pow_mul,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p (by linarith)
    (by nlinarith)) (Nat.cast_nonneg _)

lemma weights_primitive {b : ℕ → ℕ} (h : ∀ j, b j ≤ 8^(j+1))
    {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) (t : ℝ) :
    primitive (treeWeights b x t) 1 = t + cycleSum b x := by
  unfold primitive
  apply HasSum.tsum_eq
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one,treeWeights,Nat.cast_zero,zero_add,div_one,one_pow,mul_one,
    add_sub_cancel_left,Nat.cast_succ,add_assoc,one_add_one_eq_two]
  have s := (summable_nat_add_iff 1).mpr (weights_sum h p q t)
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le ?_ ?_ s
  · intro j
    exact div_nonneg (tsum_nonneg (fun _ => by positivity)) (by positivity)
  · intro j
    exact div_le_self (show 0 ≤ repetition b x j from
      tsum_nonneg fun _ => by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])

lemma tree_cut (b : ℕ → ℕ) (x : ℝ) (N : ℕ) :
    cutAt (Z b) x (N+1) = x*cutAt b x N := by
  rw [cutAt,cutAt,sum_range_succ',mul_sum]
  simp only [row,Z,Nat.cast_zero,zero_mul,add_zero]
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

lemma tree_value {b : ℕ → ℕ} {x : ℝ} (s : Summable (row b x)) :
    valAt (Z b) x = x*valAt b x := by
  unfold valAt
  apply HasSum.tsum_eq
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one,row,Z,Nat.cast_zero,zero_mul,sub_zero]
  apply (s.hasSum.mul_left x).congr_fun
  intro j
  rw [row,pow_succ]
  ring

lemma trees_summable {m : ℕ} {x : ℝ} (p : 0 ≤ x) (s : Summable (row (F m) x)) :
    Summable (row (canonical m).T x) := by
  rw [Species.tree]
  refine Summable.of_nonneg_of_le (row_nn _ p) ?_ s
  intro j
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (canonical m).T_le_F j)
    (pow_nonneg p _)

end KimPark.Sharp
