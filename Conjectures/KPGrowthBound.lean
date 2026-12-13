import Conjectures.KPLeast

/-! Bound both multiset series together at 1/8. This proof uses only
their recurrences and positivity. No bound on the ratios is required. -/
noncomputable section
namespace KimPark.Sharp
open Finset KPFinite
set_option maxHeartbeats 1000000

theorem groups_le_next (n : ℕ) : groups n ≤ forest (n+1) := by
  rw [← (diagonal (n+1) n (by omega)).2]
  exact (canonical (n+1)).T_le_F (n+1)

theorem forest_mono : Monotone forest :=
  monotone_nat_of_le_succ (fun i => (forest_le i).trans (groups_le_next i))

private theorem coefficient_majorant {u v : ℕ → ℕ} (mono : Monotone v)
    (eq : ∀ n, n * v n = msetTerm u v n) (n : ℕ) :
    v (n+1) ≤ ∑ i ∈ range (n+1), u (i+1) * v (n-i) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  rw [eq, mul_sum, msetTerm, Counts.sum_eval]
  apply sum_le_sum
  intro j _
  refine (Decode.sum_bound (c := (j+1)*u (j+1)*v (n-j)) le_rfl ?_).trans ?_
  · intro k hk _
    exact Nat.mul_le_mul_left _ (mono (by
      have := Nat.le_mul_of_pos_right (j+1) hk
      omega))
  · rw [mul_assoc (j+1), ← mul_assoc]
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

private def term (v : ℕ → ℕ) (n : ℕ) : ℝ := v n / (8:ℝ)^n

private lemma cut_bound {u v : ℕ → ℕ} (mon : Monotone v)
    (eq : ∀ n, n * v n = msetTerm u v n) (N : ℕ) :
    ∑ i ∈ range N, term v (i+1) ≤
      (∑ i ∈ range N, term u (i+1)) * ∑ j ∈ range N, term v j := by
  have step (n : ℕ) : term v (n+1) ≤
      ∑ i ∈ range (n+1), term u (i+1) * term v (n-i) := by
    have h : (v (n+1) : ℝ) ≤ ∑ i ∈ range (n+1), (u (i+1) : ℝ) * v (n-i) := by
      exact_mod_cast coefficient_majorant mon eq n
    refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (8:ℝ)^(n+1))).trans ?_
    rw [div_eq_mul_inv, sum_mul]
    refine le_of_eq (sum_congr rfl fun i hi => ?_)
    have := mem_range.mp hi
    rw [← div_eq_mul_inv,term,term,div_mul_div_comm,← pow_add,show i+1+(n-i)=n+1 by omega]
  have h := sum_le_sum (s := range N) (fun i _ => step i)
  rw [triangle (fun i => term u (i+1)) (term v)] at h
  rw [sum_mul]
  refine h.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by unfold term; positivity))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..))
    (fun j _ _ => by unfold term; positivity)

/-- If A and B bound the two partial sums, the next forest sum is
at most 1+AB/8. The next group sum is at most 1+(A'-1)B. -/
private lemma joint (N : ℕ) :
    (∑ i ∈ range (N+1), wf i) ≤ 1.25 ∧ (∑ i ∈ range (N+1), wt i) ≤ 1.5 := by
  have a : wf 0 = 1 := by simp [wf,show forest 0 = 1 from (canonical 0).f0]
  have b : wt 0 = 1 := by simp [wt,show groups 0 = 1 from (canonical 0).b0 0]
  induction N with
  | zero => norm_num [a,b]
  | succ N ih =>
    have f := cut_bound forest_mono forest_eq (N+1)
    have shift (i : ℕ) : term (fun k => groups (k-1)) (i+1) = wt i / 8 := by
      simp only [term,wt,Nat.add_sub_cancel,pow_succ]
      ring
    simp_rw [shift] at f
    simp only [div_eq_mul_inv, ← sum_mul] at f
    rw [← div_eq_mul_inv] at f
    change ∑ i ∈ range (N+1), wf (i+1) ≤ (∑ i ∈ range (N+1), wt i) / 8 * ∑ i ∈ range (N+1), wf i at f
    have ft : ∑ i ∈ range (N+1), wf (i+1) ≤ 0.25 :=
      f.trans ((mul_le_mul (div_le_div_of_nonneg_right ih.2 (by norm_num)) ih.1
        (sum_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (by positivity)) (by norm_num)).trans (by norm_num))
    have mg : Monotone groups :=
      monotone_nat_of_le_succ (fun i => (groups_le_next i).trans (forest_le _))
    have g : ∑ i ∈ range (N+1), wt (i+1) ≤ (∑ i ∈ range (N+1), wf (i+1)) * ∑ j ∈ range (N+1), wt j :=
      cut_bound mg groups_eq (N+1)
    have gt : ∑ i ∈ range (N+1), wt (i+1) ≤ 0.5 :=
      g.trans ((mul_le_mul ft ih.2 (sum_nonneg fun i _ =>
        div_nonneg (Nat.cast_nonneg _) (by positivity)) (by norm_num)).trans (by norm_num))
    rw [sum_range_succ' wf, sum_range_succ' wt, a,b]
    constructor <;> linarith

theorem partial_bound (N : ℕ) : ∑ i ∈ range (N+1), wf i ≤ 1.5 :=
  (joint N).1.trans (by norm_num)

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
