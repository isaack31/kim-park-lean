import KPGrowthWide

/-! Split a packed row into a low and high half at each step. The fold theorem
identifies this evaluation with the full sum over the original indices.
This keeps the kernel from storing thousands of suffixes of a large numeral. -/

namespace KPGrowthWide
open Finset KPFinite.Decode
open KPFinite.Window (growth)
open KPFinite (checks checks_spec evalSum)

private theorem moddigit (X u h i : ℕ) (pos : 0 < X) (hi : i < h) :
    u % X^h / X^i % X = u / X^i % X := by
  have e := Nat.mod_mod_of_dvd u (Nat.pow_dvd_pow X (show i+1 ≤ h from hi))
  rw [pow_succ, Nat.mod_mul, Nat.mod_mul (x := u), Nat.mod_mod_of_dvd u
    (Nat.pow_dvd_pow X hi.le)] at e
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos pos) (Nat.add_left_cancel e)

theorem low_coeff (u h i : ℕ) (hi : i < h) :
    coeff (u % (1 <<< (bits*h))) i = coeff u i := by
  unfold coeff bits
  rw [Nat.shiftLeft_eq, one_mul, pow_mul, coeff_eq, coeff_eq]
  exact moddigit (X growth) u h i pos hi

theorem high_coeff (u h i : ℕ) :
    coeff (u >>> (bits*h)) i = coeff u (h+i) := by
  unfold coeff bits
  rw [Nat.shiftRight_eq_div_pow, pow_mul, coeff_eq, coeff_eq, Nat.div_div_eq_div_mul,
    pow_add, X]

abbrev Rows := ℕ → ℕ
abbrev Act := ℕ → Rows → ℕ

def fold (act : Act) (s : ℕ) : ℕ → Rows → ℕ → ℕ → ℕ
  | 0, u, b, _ => act b (fun j => coeff (u j) 0)
  | r+1, u, b, n =>
    if n = 0 then 0 else
    if n = 1 then act b (fun j => coeff (u j) 0) else
    let h := n/2
    fold act s r (fun j => u j % (1 <<< (bits*h))) b h +
      (fold act s r (fun j => u j >>> (bits*h)) (b+h) (n-h) <<< (s*h))

theorem fold_eq (act : Act) (s r : ℕ) (u : Rows) (b n : ℕ) (hn : 1 ≤ n) (hr : n ≤ 2^r) :
    fold act s r u b n =
      ∑ i ∈ range n, (act (b+i) (fun j => coeff (u j) i)) <<< (s*i) := by
  induction r generalizing u b n with
  | zero =>
    simp only [pow_zero] at hr
    rw [show n = 1 by omega]
    simp [fold]
  | succ r ih =>
    by_cases one : n = 1
    · simp [one, fold]
    rw [pow_succ] at hr
    let h := n/2
    rw [fold, if_neg (by omega), if_neg one]
    dsimp only
    rw [ih _ _ (n/2) (by omega) (by omega), ih _ _ (n-n/2) (by omega) (by omega)]
    conv_rhs => arg 1; rw [show n = h+(n-h) by omega]
    rw [sum_range_add, Nat.shiftLeft_eq _ (s*(n/2)), Finset.sum_mul]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i hi
      have e : (fun j => coeff (u j % (1 <<< (bits*(n/2)))) i) =
          fun j => coeff (u j) i := funext fun _ => low_coeff _ _ _ (mem_range.mp hi)
      rw [e]
    · apply sum_congr rfl
      intro i hi
      have e : (fun j => coeff (u j >>> (bits*(n/2))) i) =
          fun j => coeff (u j) (h+i) := funext fun _ => high_coeff _ _ _
      rw [e, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_add s h,
        add_comm (s*h), pow_add, mul_assoc, add_assoc]

theorem es_sum (f : ℕ → ℕ) (n : ℕ) :
    evalSum f n = ∑ i ∈ range n, f (i+1) := by
  induction n with
  | zero => simp [evalSum]
  | succ n ih => rw [evalSum, ih, sum_range_succ]

def fastExpand (u k : ℕ) :=
  fold (fun _ x => x 0) (bits*k) 12 (fun _ => u) 0 (N/k+1)

theorem fastExpand_eq (u k : ℕ) : fastExpand u k = growth.expand u k := by
  rw [fastExpand, fold_eq _ _ 12 _ _ _ (Nat.succ_pos _)
    ((Nat.succ_le_succ (Nat.div_le_self N k)).trans (by decide)), sum_range_succ', KPFinite.Window.expand,
    es_sum, add_comm]
  simp [mul_comm k, mul_assoc]

def fastDeriv (u : ℕ) :=
  fold (fun i x => i * x 0) bits 12 (fun _ => u) 0 (N+1)

theorem fastDeriv_eq (u : ℕ) : fastDeriv u = growth.deriv u := by
  rw [fastDeriv, fold_eq _ _ 12 _ _ _ (Nat.succ_pos _) (by decide), sum_range_succ', KPFinite.Window.deriv, es_sum]
  simp

def testSmall (u : ℕ) :=
  growth.cut u == u && coeff u 0 == 1 &&
  (fold (fun _ x => if x 0 < 1 <<< growth.limit then 0 else 1) 0 12
    (fun _ => u) 0 (N+1) == 0)

private theorem all_checks {f : ℕ → Bool} (k : ℕ) (h : ∀ i, 1 ≤ i → i ≤ k → f i = true) :
    checks f k = true := by
  induction k with
  | zero => rfl
  | succ k ih => rw [checks, ih (fun i l u => h _ l (by omega)), h _ (by omega) le_rfl]; rfl

theorem testSmall_spec (u : ℕ) (test : testSmall u = true) : growth.small u = true := by
  simp only [testSmall, Bool.and_eq_true, beq_iff_eq] at test
  obtain ⟨eq,h⟩ := test
  rw [fold_eq _ _ _ _ _ _ (by decide : 1 ≤ N+1) (by decide), Finset.sum_eq_zero_iff] at h
  simp only [KPFinite.Window.small, Bool.and_eq_true, beq_iff_eq]
  refine ⟨eq, all_checks _ fun i _ hi => decide_eq_true ?_⟩
  have p := h i (mem_range_succ_iff.mpr hi)
  simp only [zero_mul, Nat.shiftLeft_zero] at p
  split at p
  · assumption
  · contradiction

def testNewton (u : Nat) (b : Nat → Nat) (j : Nat) : Nat :=
  growth.cut (evalSum (fun k => fastExpand u k * b (j-k)) j)

theorem testNewton_eq (u : Nat) (b : Nat → Nat) (j : Nat) :
    testNewton u b j = growth.newton u b j := by simp only [testNewton, fastExpand_eq, KPFinite.Window.newton]

def testBuild (u : Nat) : Nat → Nat → Nat
 | 0 => fun j => if j == 0 then 1 else 0
 | j+1 => fun k => if k == j+1 then testNewton u (testBuild u j) (j+1) / (j+1)
                  else testBuild u j k

def testGroups (m f : ℕ) (b : ℕ → ℕ) :=
  b 0 == 1 && checks (fun j => testSmall (b j) && j * b j == testNewton f b j) m

theorem testGroups_spec {m f : ℕ} {b : ℕ → ℕ} (test : testGroups m f b = true) :
    growth.groupsOK m f b = true := by
  rw [testGroups, Bool.and_eq_true] at test
  rw [KPFinite.Window.groupsOK, Bool.and_eq_true]
  refine ⟨test.1, all_checks _ fun i hi hu => ?_⟩
  have e := checks_spec test.2 i hi hu
  rw [Bool.and_eq_true, testNewton_eq] at e
  rw [Bool.and_eq_true]
  exact ⟨testSmall_spec _ e.1,e.2⟩

end KPGrowthWide
