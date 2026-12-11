import Conjectures.KimPark

namespace KimPark
open KPUpper Finset

/-! Formal exponential comparison over ℚ by finite Cauchy sums.
The auxiliary operator `eulerCoeff` multiplies each coefficient by its index. -/

private theorem rat_comm (u v : Seq) (n) : conv u v n = conv v u n := by
  unfold conv
  rw [← sum_range_reflect (fun i => u i * v (n-i))]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  simp only [Nat.add_sub_cancel, show n - (n-i) = i by omega, mul_comm]

private def eulerCoeff (u : Seq) : Seq := fun n => (n : ℚ) * u n

private theorem euler_prod (u v : Seq) (n) :
    eulerCoeff (conv u v) n = conv (eulerCoeff u) v n + conv u (eulerCoeff v) n := by
  unfold eulerCoeff conv
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have l : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [Nat.cast_sub l]
  ring

private theorem euler_pow (v : Seq) (k n : ℕ) :
    eulerCoeff (powSeq v (k+1)) n =
      ((k : ℚ)+1) * conv (powSeq v k) (eulerCoeff v) n := by
  induction k generalizing n with
  | zero =>
    have hv : conv v unitSeq = v := by
      funext i
      rw [rat_comm, unit_conv]
    simp [powSeq, hv]
  | succ k ih =>
    rw [powSeq, euler_prod, rat_comm (eulerCoeff v)]
    have he : eulerCoeff (powSeq v (k+1)) =
        fun i => ((k:ℚ)+1) * conv (powSeq v k) (eulerCoeff v) i := funext ih
    rw [he]
    have hmul : conv v (fun i => ((k:ℚ)+1) * conv (powSeq v k) (eulerCoeff v) i) n =
        ((k:ℚ)+1) * conv v (conv (powSeq v k) (eulerCoeff v)) n := by
      simp only [conv, mul_sum, mul_left_comm (v _) ((k:ℚ)+1)]
    rw [hmul, powSeq, KPUpper.assoc, Nat.cast_succ]
    ring

private theorem deriv_pow (v : Seq) (k n : ℕ) :
    deriv (powSeq v (k+1)) n = ((k:ℚ)+1) * conv (powSeq v k) (deriv v) n := by
  have he := euler_pow v k (n+1)
  have tail_eq : tail (eulerCoeff v) = deriv v := by
    funext j
    simp [tail, eulerCoeff, deriv]
  rw [rat_comm, step, tail_eq, rat_comm (deriv v)] at he
  simpa [eulerCoeff, deriv] using he

private theorem above_degree (v : Seq) (v0 : v 0 = 0) (k n : ℕ) (hn : n < k) :
    powSeq v k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [powSeq, conv]
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    cases i with
    | zero => simp [v0]
    | succ i => rw [ih (n-(i+1)) (by omega), mul_zero]

private theorem extend_exp (v : Seq) (v0 : v 0 = 0) (i n : ℕ) (hi : i ≤ n) :
    expSeq v i = ∑ k ∈ range (n+1), powSeq v k i / (k.factorial : ℚ) := by
  unfold expSeq
  refine sum_subset (range_mono (Nat.succ_le_succ hi)) ?_
  intro k _ h
  have lt : i < k := by rw [mem_range] at h; omega
  rw [above_degree v v0 k i lt, zero_div]

private theorem deriv_exp_sum (v : Seq) (n : ℕ) :
    deriv (expSeq v) n =
      ∑ k ∈ range (n+1), conv (powSeq v k) (deriv v) n / (k.factorial : ℚ) := by
  unfold deriv expSeq
  rw [sum_range_succ', show powSeq v 0 (n+1) = 0 by simp [powSeq, unitSeq],
    zero_div, add_zero, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_div_assoc]
  have h := deriv_pow v k n
  unfold deriv at h
  rw [h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  exact mul_div_mul_left _ _ (by positivity)

theorem deriv_exp (v : Seq) (v0 : v 0 = 0) (n : ℕ) :
    deriv (expSeq v) n = conv (expSeq v) (deriv v) n := by
  rw [deriv_exp_sum]
  symm
  calc
    _ = ∑ i ∈ range (n+1),
        (∑ k ∈ range (n+1), powSeq v k i / (k.factorial : ℚ)) * deriv v (n-i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [extend_exp v v0 i n (Nat.le_of_lt_succ (mem_range.mp hi))]
    _ = _ := by
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      simp only [conv, div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun i _ => by ring

theorem V_deriv (f : Seq) : deriv (V f) = fun n => deriv f n + J f n := by
  funext n
  simp only [deriv, V, x, Nat.succ_ne_zero, if_false, S, mul_add]
  rw [mul_div_cancel₀ _ (by positivity)]

/-- Differential comparison with unrestricted multiset counts.
For nonempty groups the constant term of F is ignored by x. -/
theorem allGroups_of_deriv (F P : KPLower.Seq) (_f0 : F 0 = 1) (p0 : P 0 = 1)
    (hP : ∀ i, deriv (rat P) i ≤ conv (rat P)
      (fun n => deriv (rat F) n + J (rat F) n) i) :
    ∀ i, rat P i ≤ expSeq (V (rat F)) i := by
  have v0 : V (rat F) 0 = 0 := by simp [V, x, S]
  have nn (n : ℕ) : 0 ≤ deriv (rat F) n + J (rat F) n := by
    refine add_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) ?_
    unfold J
    refine sum_nonneg fun d _ => ?_
    split
    · exact mul_nonneg (by positivity) (Nat.cast_nonneg _)
    · exact le_rfl
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [rat, p0, expSeq, powSeq, unitSeq]
    | succ n =>
      have bound : deriv (rat P) n ≤ deriv (expSeq (V (rat F))) n := by
        rw [deriv_exp _ v0, V_deriv]
        refine (hP n).trans ?_
        refine sum_le_sum fun j hj => ?_
        exact mul_le_mul_of_nonneg_right (ih j (mem_range.mp hj)) (nn _)
      exact le_of_mul_le_mul_left bound (show 0 < (n : ℚ) + 1 by positivity)

end KimPark
