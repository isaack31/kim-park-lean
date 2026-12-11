import Conjectures.KPRecurrences

/-!
Derivatives of weighted multisets. Reindexing by r = i*k separates
the k=1 term from proper divisors. This produces the two correction
series and the bounds used by the Kim–Park model.
-/
namespace KimPark
open KPLower KPFinite Finset

namespace Cycles

private lemma eval_range (f : Seq) (n : ℕ) :
    evalSum f n = ∑ i ∈ range n, f (i+1) := by
  induction n with
  | zero => simp [evalSum]
  | succ n ih => rw [evalSum, ih, sum_range_succ]

private lemma interchange (f : ℕ → Seq) (n : ℕ) :
    evalSum (fun i => evalSum (f i) n) n =
    evalSum (fun r => evalSum (fun i => f i r) n) n := by
  simp only [eval_range]
  rw [sum_comm]

private lemma multiples (f : Seq) (i n : ℕ) :
    evalSum f (n/i) = evalSum (fun r => if i ∣ r then f (r/i) else 0) n := by
  induction n with
  | zero => simp [evalSum]
  | succ n ih =>
    rw [evalSum, ← ih, Nat.succ_div]
    by_cases h : i ∣ n+1
    · simp [h, evalSum]
    · simp [h]

private lemma proper_divisor {i r : ℕ} (hi : 1 ≤ i) (h : i < r) (hd : i ∣ r) :
    i ≤ r / 2 := by
  have prod := Nat.mul_div_cancel' hd
  have hk : 2 ≤ r/i := by
    by_contra hk
    have h1 : r/i = 0 ∨ r/i = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ (Nat.lt_of_not_ge hk))
    rcases h1 with e | e
    · rw [e, Nat.mul_zero] at prod; omega
    · rw [e, Nat.mul_one] at prod; omega
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    ((Nat.mul_le_mul_left i hk).trans_eq prod)

/-- The contribution at size r of all multiplicities larger than one. -/
def proper (w : Seq) (G : ℕ → Seq) (r t : ℕ) : ℕ :=
  evalSum (fun i => if i ∣ r then i * w i * G (r/i) t else 0) (r/2)

def rest (w : Seq) (G : ℕ → Seq) (n : ℕ) : ℕ :=
  ∑ r ∈ range (n+1), proper w G (r+1) (n-r)

def weighted (w : Seq) (G : ℕ → Seq) (n : ℕ) : ℕ :=
  evalSum (fun i => evalSum (fun k => i * w i * G k (n-i*k)) (n/i)) n

private lemma split_divisors (w : Seq) (G : ℕ → Seq) (r t n : ℕ) (hr : r+1 ≤ n) :
    evalSum (fun i => if i ∣ r+1 then i * w i * G ((r+1)/i) t else 0) n =
      (r+1)*w (r+1)*G 1 t + proper w G (r+1) t := by
  let g : Seq := fun i => if i ∣ r+1 then i * w i * G ((r+1)/i) t else 0
  have h : evalSum g n = evalSum g (r+1) := by
    apply Decode.sum_limit hr
    intro i hi _
    split
    · rfl
    · have hnot : ¬ i ∣ r+1 := fun hd => by
        have := Nat.le_of_dvd (Nat.succ_pos r) hd
        omega
      exact if_neg hnot
  have h' : evalSum g r = evalSum g ((r+1)/2) := by
    apply Decode.sum_limit (by omega)
    intro i hi hir
    split
    · rfl
    · have hnot : ¬ i ∣ r+1 := fun hd => by
        have := proper_divisor hi (show i < r+1 by omega) hd
        omega
      exact if_neg hnot
  change evalSum g n = _ + evalSum g ((r+1)/2)
  rw [h, evalSum, h', add_comm]
  simp [g, Nat.div_self (Nat.succ_pos r)]

theorem separate (w : Seq) (G : ℕ → Seq) (n : ℕ) :
    weighted w G (n+1) = C (D w) (G 1) n + rest w G n := by
  have reorganize : weighted w G (n+1) =
      evalSum (fun i => evalSum (fun r =>
        if i ∣ r then i * w i * G (r/i) (n+1-r) else 0) (n+1)) (n+1) := by
    apply Decode.sum_eq
    intro i _ _
    rw [multiples]
    apply Decode.sum_eq
    intro r _ _
    by_cases h : i ∣ r
    · simp only [if_pos h, Nat.mul_div_cancel' h]
    · simp only [if_neg h]
  rw [reorganize, interchange, eval_range, rest, C, ← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  rw [Nat.add_sub_add_right]
  exact split_divisors w G r (n-r) (n+1) (mem_range.mp hr)

/-- The nontrivial-cycle divisor sum, with integer values. -/
def J (w : Seq) (n : ℕ) :=
  evalSum (fun i => if i ∣ n+1 then i * w i else 0) ((n+1)/2)

theorem cast_J (w : Seq) : KPUpper.J (rat w) = rat (J w) := by
  funext n
  unfold KPUpper.J rat J
  rw [sum_range_succ', eval_range]
  simp [Nat.cast_sum, apply_ite Nat.cast]

theorem J_mono {u v : Seq} (h : ∀ i, u i ≤ v i) (n : ℕ) : J u n ≤ J v n := by
  simp only [J, eval_range]
  apply sum_le_sum
  intro i _
  split
  · exact Nat.mul_le_mul_left _ (h _)
  · exact le_rfl

theorem J_bound {F : Seq} (hj : ∀ n, KPUpper.J (rat F) n ≤ rat F n)
    (n : ℕ) : J F n ≤ F n := by
  have hh := hj n
  rw [cast_J] at hh
  unfold rat at hh
  exact_mod_cast hh

theorem rest_const (w v : Seq) (n : ℕ) :
    rest w (fun _ => v) n = C (J w) v n := by
  apply sum_congr rfl
  intro r _
  unfold proper J
  rw [mul_comm _ (v _), Decode.sum_mul]
  apply Decode.sum_eq
  intro i _ _
  split <;> simp [mul_comm]

theorem rest_mono (w : Seq) {G U : ℕ → Seq}
    (h : ∀ k t, G k t ≤ U k t) (n : ℕ) :
    rest w G n ≤ rest w U n := by
  unfold rest
  apply sum_le_sum
  intro r _
  simp only [proper, eval_range]
  apply sum_le_sum
  intro i _
  split
  · exact Nat.mul_le_mul_left _ (h _ _)
  · exact le_rfl

def slots (B : ℕ → Seq) (j k t : ℕ) := if k ≤ j then B (j-k) t else 0

def Q (F : Seq) (B : ℕ → Seq) (j : ℕ) : Seq := rest F (slots B j)

theorem weighted_slots (F : Seq) (B : ℕ → Seq) (j n : ℕ) :
    weighted F (slots B j) n =
      evalSum (fun i => evalSum (fun k => i * F i * B (j-k) (n-i*k))
        (min j (n/i))) n := by
  apply Decode.sum_eq
  intro i hi hin
  apply Decode.sum_limit (min_le_right _ _)
  intro k hk hk'
  by_cases h : k ≤ j
  · rw [if_pos (le_min h hk')]
    simp [slots, h]
  · rw [if_neg (show ¬ k ≤ min j (n/i) by omega)]
    simp [slots, h]

theorem Q_bound {m : ℕ} {B : ℕ → Seq}
    (mon : ∀ j k, j ≤ k → k ≤ m → ∀ i, B j i ≤ B k i)
    (F : Seq) (j : ℕ) (hj : j ≤ m) (n : ℕ) :
    Q F B j n ≤ C (J F) (B j) n := by
  rw [← rest_const]
  apply rest_mono
  intro k t
  unfold slots
  split
  · exact mon _ _ (Nat.sub_le _ _) hj _
  · exact Nat.zero_le _

end Cycles

variable {m : ℕ} {F : Seq} {B : ℕ → Seq}

/-- The ordinary derivative of a multiset of nonempty trees. -/
theorem forest_cycle_deriv {T : Seq}
    (hF : ∀ n, n * F n = msetTerm T F n) (n : ℕ) :
    D F n = C F (fun i => D T i + Cycles.J T i) n := by
  rw [D, hF]
  change Cycles.weighted T (fun _ => F) (n+1) = _
  rw [Cycles.separate, Cycles.rest_const, C_add', comm (D T) F, comm (Cycles.J T) F]

/-- The slot derivative splits into the multiplicity-one term and Q. -/
theorem group_cycle_deriv
    (hB : ∀ j n, j ≤ m → n * B j n =
      evalSum (fun i => evalSum (fun k => i * F i * B (j-k) (n-i*k))
        (min j (n/i))) n)
    (j : ℕ) (hj : 1 ≤ j) (hm : j ≤ m) (n : ℕ) :
    D (B j) n = C (B (j-1)) (D F) n + Cycles.Q F B j n := by
  have he : Cycles.slots B j 1 = B (j-1) := by
    funext t
    simp [Cycles.slots, hj]
  rw [D, hB _ _ hm, ← Cycles.weighted_slots, Cycles.separate, he, comm]
  rfl

/-- Derivative majorant for P, valid also for any other nonzero
group capacity j ≤ m. It does not need the estimate J F ≤ F. -/
theorem slots_deriv_le
    (hB : ∀ j n, j ≤ m → n * B j n =
      evalSum (fun i => evalSum (fun k => i * F i * B (j-k) (n-i*k))
        (min j (n/i))) n)
    (mon : ∀ j k, j ≤ k → k ≤ m → ∀ i, B j i ≤ B k i)
    (j : ℕ) (hj : 1 ≤ j) (hm : j ≤ m) (n : ℕ) :
    KPUpper.deriv (rat (B j)) n ≤
      KPUpper.conv (rat (B j)) (fun i => KPUpper.deriv (rat F) i + KPUpper.J (rat F) i) n := by
  have h : D (B j) n ≤ C (B j) (fun i => D F i + Cycles.J F i) n := by
    rw [group_cycle_deriv hB j hj hm, C_add', comm (B j) (Cycles.J F)]
    exact Nat.add_le_add (C_mono (mon _ _ (Nat.sub_le _ _) hm) (D F) n)
      (Cycles.Q_bound mon F j hm n)
  have he : (fun i => KPUpper.deriv (rat F) i + KPUpper.J (rat F) i) =
      rat (fun i => D F i + Cycles.J F i) := by
    rw [cast_deriv, Cycles.cast_J]
    funext i
    simp [rat]
  rw [he, cast_deriv, cast_conv]
  unfold rat
  exact_mod_cast h

/-- Supply dF, dB, boundR and boundQ of KPLower.Model, then the
exponential-majorant derivative condition for P = B (m−1). -/
theorem cycle_bounds (hm : 3 ≤ m)
    (hF : ∀ n, n * F n = msetTerm (Z (B m)) F n)
    (hB : ∀ j n, j ≤ m → n * B j n =
      evalSum (fun i => evalSum (fun k => i * F i * B (j-k) (n-i*k))
        (min j (n/i))) n)
    (mon : ∀ j k, j ≤ k → k ≤ m → ∀ i, B j i ≤ B k i)
    (ht : ∀ i, Z (B m) i ≤ F i)
    (hj : ∀ n, KPUpper.J (rat F) n ≤ rat F n) :
    (∀ i, D F i = C F (fun j => D (Z (B m)) j + Cycles.J (Z (B m)) j) i) ∧
    (∀ i, D (B m) i = C (B (m-1)) (D F) i + Cycles.Q F B m i) ∧
    (∀ i, Cycles.J (Z (B m)) i ≤ F i) ∧
    (∀ i, Cycles.Q F B m i ≤ C F (B m) i) ∧
    (∀ i, KPUpper.deriv (rat (B (m-1))) i ≤
      KPUpper.conv (rat (B (m-1)))
        (fun n => KPUpper.deriv (rat F) n + KPUpper.J (rat F) n) i) := by
  have hJ := Cycles.J_bound hj
  exact ⟨forest_cycle_deriv hF,
    group_cycle_deriv hB m (by omega) le_rfl,
    fun i => (Cycles.J_mono ht i).trans (hJ i),
    fun i => (Cycles.Q_bound mon F m le_rfl i).trans (C_mono hJ (B m) i),
    slots_deriv_le hB mon (m-1) (by omega) (by omega)⟩

end KimPark
