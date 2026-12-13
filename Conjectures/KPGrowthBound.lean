import Conjectures.KPLeast

/-! A purely coefficientwise majorant for the auxiliary series of Section 2.
Use the k=1 bound on each multiset recurrence and control the partial sums
at 1/8, avoiding a separate encoding by plane trees. -/
noncomputable section
namespace KimPark.Sharp
open Finset KPFinite
set_option maxHeartbeats 1000000

theorem groups_le_next (n : ℕ) : groups n ≤ forest (n+1) := by
  rw [← (diagonal (n+1) n (by omega)).2]
  exact (canonical (n+1)).T_le_F (n+1)

theorem forest_mono : Monotone forest :=
  monotone_nat_of_le_succ (fun i => (forest_le i).trans (groups_le_next i))

theorem groups_lt (n : ℕ) : groups n < 3*forest n := by
  let m := max 3 n
  have t := (conjecture_4_2 m (le_max_left ..)).2 (n+1) (by omega)
  rw [treeCard,forestCard,Species.tree,KPLower.Z,Nat.add_sub_cancel] at t
  change B m m n < 3 * F m n at t
  obtain ⟨a,b⟩ := diagonal m n (le_max_right ..)
  rwa [a,b] at t

theorem coefficient_majorant (n : ℕ) :
    forest (n+1) ≤ ∑ i ∈ range (n+1), groups i * forest (n-i) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  rw [forest_eq, mul_sum]
  unfold msetTerm
  suffices ∀ j ≤ n+1, evalSum (fun i => evalSum
      (fun k => i * groups (i-1) * forest (n+1-i*k)) ((n+1)/i)) j ≤
      ∑ i ∈ range j, (n+1)*(groups i * forest (n-i)) from this _ le_rfl
  intro j hj
  induction j with
  | zero => simp [evalSum]
  | succ j ih =>
    rw [evalSum,sum_range_succ]
    apply Nat.add_le_add (ih (by omega))
    have h := Decode.sum_bound (m := (n+1)/(j+1)) (M := (n+1)/(j+1))
      (f := fun k => (j+1)*groups j*forest (n+1-(j+1)*k))
      (c := (j+1)*groups j*forest (n-j)) le_rfl (by
        intro k hk _
        exact Nat.mul_le_mul_left _ (forest_mono (by
          have := Nat.le_mul_of_pos_right (j+1) hk
          omega)))
    refine h.trans ?_
    rw [mul_assoc (j+1), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)

private theorem triangle (a b : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, ∑ i ∈ range (n+1), a i * b (n-i) =
    ∑ i ∈ range N, a i * ∑ j ∈ range (N-i), b j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => a i * b (N-i)),
        sum_range_succ (fun i => a i * ∑ j ∈ range (N+1-i), b j)]
    rw [← add_assoc, ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      rw [show N+1-i=N-i+1 by omega,sum_range_succ,mul_add]
    · simp

def wf (n : ℕ) : ℝ := forest n / (8:ℝ)^n
def wt (n : ℕ) : ℝ := groups n / (8:ℝ)^n

lemma scaled_majorant (n : ℕ) :
    8 * wf (n+1) ≤ ∑ i ∈ range (n+1), wt i * wf (n-i) := by
  have h : (forest (n+1) : ℝ) ≤ ∑ i ∈ range (n+1), (groups i:ℝ)*forest (n-i) := by
    exact_mod_cast coefficient_majorant n
  have t := div_le_div_of_nonneg_right h (by positivity : 0 ≤ (8:ℝ)^n)
  simp only [div_eq_mul_inv, sum_mul] at t
  refine le_trans ?_ (t.trans ?_)
  · unfold wf
    rw [pow_succ]
    exact le_of_eq (by ring)
  · apply le_of_eq
    apply sum_congr rfl
    intro i hi
    have hle : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold wf wt
    rw [div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hle, div_eq_mul_inv]

theorem partial_bound (N : ℕ) : ∑ i ∈ range (N+1), wf i ≤ 1.5 := by
  have a : wf 0 = 1 := by simp [wf,show forest 0 = 1 from (canonical 0).f0]
  have b : wt 0 = 1 := by simp [wt,show groups 0 = 1 from (canonical 0).b0 0]
  induction N with
  | zero => simp [a]; norm_num
  | succ N ih =>
    have t : ∑ i ∈ range (N+1), wt i ≤ 2.5 := by
      rw [sum_range_succ',b]
      rw [sum_range_succ',a] at ih
      have q : ∑ i ∈ range N, wt (i+1) ≤ 3 * ∑ i ∈ range N, wf (i+1) := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        unfold wt wf
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (groups_lt (i+1)).le
      linarith
    have tail := sum_le_sum (s := range (N+1)) (fun n _ => scaled_majorant n)
    rw [← mul_sum, triangle] at tail
    have lim : ∑ i ∈ range (N+1), wt i * ∑ j ∈ range (N+1-i), wf j ≤
        ∑ i ∈ range (N+1), wt i * 1.5 := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (by unfold wt; positivity)
      apply le_trans _ ih
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..))
        (fun j _ _ => by unfold wf; positivity)
    rw [← sum_mul] at lim
    rw [sum_range_succ',a]
    linarith

theorem majorant (n : ℕ) : forest n ≤ 8^n := by
  by_cases z : n = 0
  · subst n
    simpa [forest,F] using (canonical 0).f0.le
  have h := partial_bound n
  rw [sum_range_succ] at h
  have a : 1 ≤ ∑ i ∈ range n, wf i := by
    have k := single_le_sum (f := wf) (fun j _ => by unfold wf; positivity)
      (show 0 ∈ range n by simp [Nat.pos_of_ne_zero z])
    simpa [wf,show forest 0 = 1 from (canonical 0).f0] using k
  have u : wf n ≤ 1 := by linarith
  have v := (div_le_iff₀ (by positivity : 0 < (8:ℝ)^n)).mp u
  rw [one_mul] at v
  exact_mod_cast v

end KimPark.Sharp
