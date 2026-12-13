import Conjectures.KPSlice

/-! Newton's recurrence, first for partial vertex sums and then for
convergent series. Both nesting levels use the same coefficient identity. -/
noncomputable section
namespace KimPark.Sharp
open Finset KPFinite
set_option maxHeartbeats 1300000

private lemma slice_eq (v b : ℕ → ℕ) (n k : ℕ) :
    v 0*b n + evalSum (fun i => v i*b (n-i*k)) (n/k) = slice v b k n := by
  rw [slice,sum_range_succ',Counts.sum_eval]
  simp [add_comm]

variable {v : ℕ → ℕ} {G : ℕ → ℕ → ℕ}
  (recG : ∀ j n, j * G j n = groupTerm v G j n)
include recG

lemma group_row (x : ℝ) (j n : ℕ) :
    (j+1:ℝ)*row (G (j+1)) x n =
    ∑ i ∈ range (j+1), row (slice v (G (j-i)) (i+1)) x n := by
  have e := recG (j+1) n
  rw [groupTerm,Counts.sum_eval] at e
  simp only [Nat.succ_sub_succ_eq_sub,slice_eq] at e
  unfold row
  rw [← mul_assoc,← Nat.cast_succ,← Nat.cast_mul,e,Nat.cast_sum,sum_mul]

lemma group_cut {x : ℝ} (p : 0 ≤ x) (N j : ℕ) :
    mark (fun i => cutAt (G i) x N) j ≤
      conv (fun i => cutAt v (x^(i+1)) N) (fun i => cutAt (G i) x N) j := by
  unfold mark conv cutAt
  rw [mul_sum]
  simp_rw [group_row recG]
  rw [sum_comm]
  exact sum_le_sum (fun i _ => slice_cut v (G (j-i)) p (Nat.succ_pos i) N)

lemma group_value {x : ℝ} (p : 0 ≤ x)
    (sv : ∀ i : ℕ, Summable (row v (x^(i+1)))) (j : ℕ)
    (sg : ∀ i ≤ j+1, Summable (row (G i) x)) :
    mark (fun i => valAt (G i) x) j =
      conv (fun i => valAt v (x^(i+1))) (fun i => valAt (G i) x) j := by
  have h (i : ℕ) (_ : i ∈ range (j+1)) :=
    slice_value p (Nat.succ_pos i) (sv i) (sg (j-i) (by omega))
  have a := (sg (j+1) le_rfl).hasSum.mul_left (j+1:ℝ)
  exact (a.congr_fun (fun n => (group_row recG x j n).symm)).unique (hasSum_sum h)

end KimPark.Sharp
