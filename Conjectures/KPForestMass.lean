import Conjectures.KPSlice
import Conjectures.KPInventory

/-! Partition a forest of weight n by its number of components. The same
partition computes the total mass for a cutoff or a summable vertex series. -/
noncomputable section
namespace KimPark.Sharp
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

lemma unit_cut {v : ℕ → ℕ} (e : ∀ n, v n = if n = 0 then 1 else 0)
    (x : ℝ) (N : ℕ) : cutAt v x N = 1 := by
  rw [cutAt,sum_range_succ']
  simp [row,e]

lemma unit_value {v : ℕ → ℕ} (e : ∀ n, v n = if n = 0 then 1 else 0)
    (x : ℝ) : valAt v x = 1 := by
  rw [valAt,tsum_eq_single 0]
  · simp [row,e]
  · intro j hj
    simp [row,e,hj]

namespace Inventory
variable (v : ℕ → ℕ)

private lemma part_fiber (j n : ℕ) :
    parts v j n = (sets v n).filter (fun a => a.card = j) := by
  ext a
  simp [parts,and_comm]

lemma parts_above {j n : ℕ} (hj : n < j) : L v j n = 0 := by
  rw [L,part_fiber,card_eq_zero]
  ext a
  simp only [mem_filter,mem_sets,notMem_empty,iff_false]
  intro h
  have := length_bound (pos v) a
  omega

lemma sum_parts (x : ℝ) {n N : ℕ} (h : n ≤ N) :
    ∑ j ∈ range (N+1), row (L v j) x n = row (total v) x n := by
  unfold row
  rw [← sum_mul,← Nat.cast_sum]
  simp only [L,part_fiber,total]
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
  intro a ha
  have := (mem_sets v n a).mp ha
  exact mem_range.mpr (Nat.lt_succ_of_le ((length_bound (pos v) a).trans (this.le.trans h)))

lemma cut_parts (x : ℝ) (N : ℕ) :
    HasSum (fun j => cutAt (L v j) x N) (cutAt (total v) x N) := by
  have fin (j : ℕ) (hj : j ∉ range (N+1)) : cutAt (L v j) x N = 0 := by
    refine sum_eq_zero fun n hn => ?_
    simp only [mem_range] at hj hn
    simp [row,parts_above v (show n < j by omega)]
  have e : HasSum (fun j => cutAt (L v j) x N)
      (∑ j ∈ range (N+1), cutAt (L v j) x N) := hasSum_sum_of_ne_finset_zero fin
  have h : ∑ j ∈ range (N+1), cutAt (L v j) x N = cutAt (total v) x N := by
    unfold cutAt
    rw [sum_comm]
    exact sum_congr rfl fun _ hn => sum_parts v x (Nat.le_of_lt_succ (mem_range.mp hn))
  rwa [h] at e

lemma value_parts {x : ℝ} (p : 0 ≤ x) (sf : Summable (row (total v) x)) :
    (∀ j, Summable (row (L v j) x)) ∧
    HasSum (fun j => valAt (L v j) x) (valAt (total v) x) := by
  let f (n j : ℕ) := row (L v j) x n
  have hn (n : ℕ) : HasSum (f n) (row (total v) x n) := by
    rw [← sum_parts v x (le_refl n)]
    apply hasSum_sum_of_ne_finset_zero (f := f n)
    intro j hj
    simp only [mem_range] at hj
    simp [f,row,parts_above v (show n < j by omega)]
  have eq : (fun n => ∑' j, f n j) = row (total v) x := funext (fun n => (hn n).tsum_eq)
  have both : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg (fun _ => row_nn _ p _)).mpr
      ⟨fun n => (hn n).summable,eq.symm ▸ sf⟩
  have sw := (summable_prod_of_nonneg (fun _ => row_nn _ p _)).mp both.prod_symm
  refine ⟨sw.1,sw.2.hasSum_iff.mpr ?_⟩
  change (∑' j, ∑' n, f n j) = valAt (total v) x
  rw [both.tsum_comm]
  exact tsum_congr fun n => (hn n).tsum_eq

end Inventory
end KimPark.Sharp
