import Tree

/-! Sum the Lambert series by the smaller of its two indices. Splitting at
48 gives disjoint regions i ≤ 48 and i ≥ 49. In the latter range the
multiplicity is at most 2300 / 49. -/

namespace KPGrowthWide
open Finset
open KPFinite (evalSum repeated)
open KPFinite.Window (growth)
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def smallRange (u i : ℕ) :=
  fold (fun k _ => if k = 0 then 0 else i * coeff u i)
    (bits*i) 12 (fun _ => 0) 0 (N/i+1)

def largeRange (u k : ℕ) :=
  fold (fun i a => if i ≤ 48 then 0 else i * a 0)
    (bits*k) 12 (fun _ => u) 0 (N/k+1)

def testLam (u : ℕ) :=
  evalSum (smallRange u) 48 + evalSum (largeRange u) (N/49)

private theorem smallRange_eq (u i : ℕ) :
    smallRange u i = repeated (i * coeff u i) (bits*i) (N/i) := by
  rw [smallRange, fold_eq _ _ _ _ _ _ (Nat.succ_pos _)
    ((Nat.succ_le_succ (Nat.div_le_self N i)).trans (by decide)), sum_range_succ',
    KPFinite.Decode.repeated_eq (cfg := growth), es_sum]
  simp only [zero_add, Nat.succ_ne_zero, if_false, if_true, Nat.shiftLeft_eq,
    KPFinite.Decode.X, mul_assoc, pow_mul, zero_mul, add_zero]

private theorem largeRange_eq (u k : ℕ) :
    largeRange u k = evalSum (fun i =>
      if i ≤ 48 then 0 else i * coeff u i * KPFinite.Decode.X growth^(i*k)) (N/k) := by
  rw [largeRange, fold_eq _ _ _ _ _ _ (Nat.succ_pos _)
    ((Nat.succ_le_succ (Nat.div_le_self N k)).trans (by decide)), sum_range_succ',es_sum]
  simp only [zero_add, if_pos (show 0 ≤ 48 by decide), Nat.shiftLeft_eq, zero_mul, add_zero]
  apply sum_congr rfl
  intro i hi
  rw [mul_assoc bits k, mul_comm k (i+1), pow_mul, KPFinite.Decode.X]
  split <;> simp

private theorem extended (x : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    evalSum x (N/k) =
      evalSum (fun i => if i*k ≤ N then x i else 0) N := by
  symm
  apply KPFinite.Decode.sum_limit (Nat.div_le_self N k)
  intro i _ _
  simp only [Nat.le_div_iff_mul_le hk]

private theorem swapSum (x : ℕ → ℕ → ℕ) (j k : ℕ) :
    evalSum (fun i => evalSum (x i) k) j =
    evalSum (fun t => evalSum (fun i => x i t) j) k := by
  simp only [es_sum]
  rw [sum_comm]

private theorem sum_split (x : ℕ → ℕ) (a n : ℕ) (ha : a ≤ n) :
    evalSum x n = evalSum x a + evalSum (fun i => if i ≤ a then 0 else x i) n := by
  have t := KPFinite.Decode.sum_limit (f := fun i => if i ≤ a then x i else 0) (g := x)
    ha (fun _ _ _ => rfl)
  rw [← t, es_sum, es_sum, es_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split <;> omega

theorem testLam_eq (u : ℕ) : testLam u = growth.lambert u := by
  let t (i k : ℕ) := i * coeff u i * KPFinite.Decode.X growth^(i*k)
  have e : growth.lambert u = evalSum (fun i => evalSum (t i) (N/i)) N := by
    unfold KPFinite.Window.lambert
    exact KPFinite.Decode.sum_eq fun i _ _ => KPFinite.Decode.repeated_eq (cfg := growth) _ _ _
  rw [e, sum_split _ 48 N (by decide), testLam]
  apply congrArg₂ (· + ·)
  · exact KPFinite.Decode.sum_eq fun i _ _ => (smallRange_eq u i).trans (KPFinite.Decode.repeated_eq (cfg := growth) _ _ _)
  let g (i k : ℕ) := if i*k ≤ N then if i ≤ 48 then 0 else t i k else 0
  have reduce : evalSum (fun i => if i ≤ 48 then 0 else evalSum (t i) (N/i)) N =
      evalSum (fun i => evalSum (g i) (N/49)) N := by
    apply KPFinite.Decode.sum_eq
    intro i hi hin
    by_cases small : i ≤ 48
    · simp only [if_pos small, g, ite_self, es_sum, sum_const_zero]
    rw [if_neg small, extended _ i hi]
    apply KPFinite.Decode.sum_limit (Nat.div_le_self N 49)
    intro k hk hkn
    unfold g
    simp only [if_neg small, mul_comm k i, Nat.le_div_iff_mul_le (by decide : 0 < 49)]
    have mult : k*49 ≤ i*k := by rw [mul_comm k]; exact Nat.mul_le_mul_right k (by omega)
    split_ifs <;> omega
  rw [reduce, swapSum g N (N/49)]
  apply KPFinite.Decode.sum_eq
  intro k hk _
  rw [largeRange_eq, extended _ k hk]

theorem forests_fast {u b : ℕ} (a : testSmall u = true)
    (e : fastDeriv u = growth.cut (u * testLam (b <<< bits))) : growth.forestsOK u b = true := by
  rw [KPFinite.Window.forestsOK,Bool.and_eq_true,beq_iff_eq]
  rw [fastDeriv_eq,testLam_eq] at e
  exact ⟨testSmall_spec _ a,e⟩
end KPGrowthWide
