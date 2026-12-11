import Conjectures.KPRecurrences
namespace KimPark
open KPLower KPFinite Finset

/-! Bounds for two and three groups directly from the natural-number
Newton recurrence, without hypotheses on the constant term of A. -/

private theorem with_zero (f : Seq) (n : ℕ) :
    f 0 + evalSum f n = ∑ i ∈ range (n+1), f i := by
  induction n with
  | zero => simp [evalSum]
  | succ n ih => rw [evalSum, ← add_assoc, ih, sum_range_succ _ (n+1)]

private def cycleTerm (A B : Seq) (k n : ℕ) :=
  A 0 * B n + evalSum (fun i => A i * B (n-i*k)) (n/k)

private theorem cycle_range (A B : Seq) (k n : ℕ) :
    cycleTerm A B k n = ∑ i ∈ range (n/k+1), A i * B (n-i*k) := by
  simpa only [cycleTerm, zero_mul, Nat.sub_zero] using
    with_zero (fun i => A i * B (n-i*k)) (n/k)

private theorem fixed_cycle (A B : Seq) (n) : cycleTerm A B 1 n = C A B n := by
  simp [cycle_range, C]

private theorem transposition (A B : Seq) (empty : ∀ i, B i = if i = 0 then 1 else 0)
    (n : ℕ) : cycleTerm A B 2 n = diag A n := by
  rw [cycle_range, sum_eq_single (n/2)]
  · unfold KPLower.diag
    rw [empty]
    have h : n - n / 2 * 2 = 0 ↔ n % 2 = 0 := by omega
    simp only [h]
    split <;> simp
  · intro i hi ne
    have := mem_range.mp hi
    rw [empty, if_neg (by omega), mul_zero]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

variable (A : Seq) (G : ℕ → Seq)
    (empty : ∀ i, G 0 i = if i = 0 then 1 else 0)
    (group : ∀ j n, j * G j n = groupTerm A G j n)
include empty group

theorem group_one (n : ℕ) : G 1 n = A n := by
  have h := group 1 n
  change 1 * G 1 n = 0 + cycleTerm A (G 0) 1 n at h
  have unit : G 0 = E := by
    funext i
    rw [empty]
    cases i <;> simp [E]
  rw [one_mul, zero_add, fixed_cycle, unit, comm, C_E] at h
  exact h

theorem group_two (n : ℕ) : 2 * G 2 n = C A A n + diag A n := by
  have h := group 2 n
  change 2 * G 2 n = 0 + cycleTerm A (G 1) 1 n + cycleTerm A (G 0) 2 n at h
  rw [zero_add, fixed_cycle, funext (group_one A G empty group),
    transposition A (G 0) empty] at h
  exact h

theorem group_three (n : ℕ) : C A (C A A) n ≤ 6 * G 3 n := by
  have h := group 3 n
  change 3 * G 3 n = 0 + cycleTerm A (G 2) 1 n +
    cycleTerm A (G 1) 2 n + cycleTerm A (G 0) 3 n at h
  rw [zero_add, fixed_cycle] at h
  have hle : ∀ i, C A A i ≤ 2 * G 2 i := by
    intro i
    rw [group_two A G empty group]
    exact Nat.le_add_right _ _
  have bound := C_mono' A (v := fun i => 2 * G 2 i) hle n
  rw [C_smul] at bound
  omega

end KimPark
