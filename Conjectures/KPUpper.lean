import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-! A coefficientwise upper bound for Kim–Park's Conjecture 4.2.
Only finite sums over the rationals are used. The hypotheses on the
generating series are explicit in the final theorem. -/

namespace KPUpper
open Finset
abbrev Seq := ℕ → ℚ

def conv (u v : Seq) (m : ℕ) := ∑ i ∈ range (m+1), u i * v (m-i)
def deriv (u : Seq) : Seq := fun n => (n+1 : ℚ) * u (n+1)
def tail (u : Seq) : Seq := fun i => u (i+1)

@[simp] theorem conv_zero (u v : Seq) : conv u v 0 = u 0 * v 0 := by simp [conv]

theorem step (u v : Seq) (k) :
    conv u v (k+1) = conv (tail u) v k + u 0 * v (k+1) := by
  unfold conv
  rw [sum_range_succ']
  simp [tail]

theorem distribute (u v w : Seq) (a : ℚ) (k : ℕ) :
    conv (fun i => u i + a * v i) w k = conv u w k + a * conv v w k := by
  simp [conv, add_mul, mul_assoc, sum_add_distrib, mul_sum]

theorem assoc (u v w : Seq) (k) :
    conv (conv u v) w k = conv u (conv v w) k := by
  induction k generalizing u with
  | zero => simp [mul_assoc]
  | succ k ih =>
    have h : tail (conv u v) = fun i => conv (tail u) v i + u 0 * tail v i :=
      funext fun _ => step _ _ _
    rw [step, h, distribute, ih, step u, step v, conv_zero]
    ring

def unitSeq : Seq := fun n => if n = 0 then 1 else 0
@[simp] theorem unit_conv (u : Seq) (n) : conv unitSeq u n = u n := by
  simp [conv, unitSeq]

def powSeq (v : Seq) : ℕ → Seq
  | 0 => unitSeq
  | k+1 => conv v (powSeq v k)

def expSeq (v : Seq) (n : ℕ) : ℚ :=
  ∑ k ∈ range (n+1), powSeq v k n / (k.factorial : ℚ)

def c : ℚ := 25 / 24
def term (k : ℕ) : ℚ := c ^ k / (k.factorial : ℚ)

lemma pos_term (k : ℕ) : 0 < term k := by
  unfold term c
  apply div_pos (by positivity)
  exact_mod_cast Nat.factorial_pos k

lemma ratio (k : ℕ) (hk : 4 ≤ k) : 4 * term (k+1) ≤ term k := by
  have eq : ((k:ℚ)+1) * term (k+1) = c * term k := by
    unfold term
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hn : (k : ℚ) + 1 ≠ 0 := by positivity
    have hf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    field_simp
  have h : (4:ℚ) ≤ k := by exact_mod_cast hk
  have aux := mul_le_mul_of_nonneg_right (show (5:ℚ) ≤ k+1 by linarith) (pos_term (k+1)).le
  unfold c at eq
  linarith [pos_term k]

lemma taylor (r : ℕ) : (∑ k ∈ range r, term k) < 1417 / 500 := by
  by_cases hr : r < 7
  · interval_cases r <;> norm_num [sum_range_succ, term, c, Nat.factorial]
  have h : (∑ k ∈ range r, term k) + 4/3 * term r < 1417 / 500 := by
    have h4 : 7 ≤ r := by omega
    clear hr
    induction r, h4 using Nat.le_induction with
    | base => norm_num [sum_range_succ, term, c, Nat.factorial]
    | succ r hr ih =>
      rw [sum_range_succ]
      linarith [ratio r (by omega)]
  linarith [pos_term r]

theorem pow_nonneg (v : Seq) (hv : ∀ i, 0 ≤ v i) (k n : ℕ) :
    0 ≤ powSeq v k n := by
  induction k generalizing n with
  | zero => simp [powSeq, unitSeq]; split <;> norm_num
  | succ k ih =>
    rw [powSeq]
    unfold conv
    exact sum_nonneg fun i _ => mul_nonneg (hv i) (ih _)

theorem power_bound (v d : Seq) (hv : ∀ i, 0 ≤ v i)
    (hstep : ∀ n, conv v d n ≤ c * d n) (k n : ℕ) :
    conv (powSeq v k) d n ≤ c ^ k * d n := by
  induction k generalizing n with
  | zero => simp [powSeq]
  | succ k ih =>
    rw [powSeq, assoc]
    calc
      _ ≤ ∑ i ∈ range (n+1), v i * (c^k * d (n-i)) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (hv _)
      _ = c^k * conv v d n := by
        rw [conv, mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ ≤ c ^ k * (c * d n) :=
        mul_le_mul_of_nonneg_left (hstep _) (pow_nonneg' k)
      _ = _ := by ring
where
  pow_nonneg' (k : ℕ) : 0 ≤ c ^ k := by unfold c; positivity

theorem exp_conv_le (v d : Seq) (hv : ∀ i, 0 ≤ v i)
    (hd : ∀ i, 0 ≤ d i) (n : ℕ) :
    conv (expSeq v) d n ≤
      ∑ k ∈ range (n+2), conv (powSeq v k) d n / (k.factorial : ℚ) := by
  calc
    _ ≤ ∑ i ∈ range (n+1),
        (∑ k ∈ range (n+2), powSeq v k i / (k.factorial : ℚ)) * d (n-i) := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_right _ (hd _)
      unfold expSeq
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by have := mem_range.mp hi; omega))
      intro k _ _
      exact div_nonneg (pow_nonneg v hv _ _) (by positivity)
    _ = _ := by
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      simp only [conv, div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun i _ => by ring

/-- The order-one term contributes the full surplus a. This is the
finite rational replacement for using exp(25/24) < 1417/500. -/
theorem exp_bound (v d a : Seq) (hv : ∀ i, 0 ≤ v i)
    (hd : ∀ i, 0 < d i) (ha : ∀ i, 0 ≤ a i)
    (hstep : ∀ n, conv v d n + a n ≤ c * d n) (n : ℕ) :
    conv (expSeq v) d n + a n < 1417 / 500 * d n := by
  have weak : ∀ i, conv v d i ≤ c * d i := fun i => by linarith [hstep i, ha i]
  have individual (k : ℕ) : conv (powSeq v k) d n / (k.factorial : ℚ) +
      (if k = 1 then a n else 0) ≤ term k * d n := by
    by_cases hk : k = 1
    · subst k
      have h : conv unitSeq d = d := funext (unit_conv d)
      simpa [term, powSeq, assoc, h] using hstep n
    · simp only [if_neg hk, add_zero, term]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (power_bound v d hv weak _ _) (by positivity)
  have summing := sum_le_sum (s := range (n+2)) (fun k _ => individual k)
  rw [sum_add_distrib, ← sum_mul] at summing
  have hs : (∑ k ∈ range (n+2), if k = 1 then a n else 0) = a n := by
    simp [show 1 < n+2 by omega]
  rw [hs] at summing
  calc
    _ ≤ (∑ k ∈ range (n+2), conv (powSeq v k) d n / (k.factorial : ℚ)) + a n :=
      add_le_add (exp_conv_le v d hv (fun i => (hd i).le) n) (le_refl _)
    _ ≤ (∑ k ∈ range (n+2), term k) * d n := summing
    _ < _ := mul_lt_mul_of_pos_right (taylor (n+2)) (hd _)

theorem deriv_upper (v d a q p b : Seq)
    (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, 0 < d i)
    (ha : ∀ i, 0 ≤ a i) (hqa : ∀ i, q i ≤ a i)
    (hstep : ∀ n, conv v d n + a n ≤ c * d n)
    (hp : ∀ n, p n ≤ expSeq v n)
    (hb : ∀ n, deriv b n = conv p d n + q n) (n : ℕ) :
    deriv b n < 1417 / 500 * d n := by
  rw [hb]
  have h : conv p d n ≤ conv (expSeq v) d n :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp i) (hd _).le
  exact lt_of_le_of_lt (add_le_add h (hqa n))
    (exp_bound v d a hv hd ha hstep n)

/-- The three initial values and the elementary forest-counting bound
imply strict positivity and the doubling estimate. -/
theorem growth (f : Seq) (h0 : f 0 = 1) (h1 : f 1 = 1)
    (h2 : f 2 = 2) (h3 : f 3 = 5)
    (hg : ∀ n : ℕ, 2 * f (n+3) + 2 * f (n+2) ≤ f (n+4)) :
    (∀ n, 0 < f n) ∧ (∀ n : ℕ, 2 * f (n+1) ≤ f (n+2)) := by
  have pos : ∀ n, 0 < f n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [h0, h1, h2, h3]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n-4, by omega⟩
      linarith [ih (k+2) (by omega), ih (k+3) (by omega), hg k]
  refine ⟨pos, ?_⟩
  intro n
  by_cases hn : n < 2
  · interval_cases n <;> norm_num [h1,h2,h3]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  change 2 * f (k+3) ≤ f (k+4)
  linarith [hg k, pos (k+2)]

theorem shift_bound (f : Seq) (h1 : f 1 = 1) (h3 : f 3 = 5)
    (hf : ∀ i, 0 < f i) (hd : ∀ n : ℕ, 2 * f (n+1) ≤ f (n+2))
    (hg : ∀ n : ℕ, 2 * f (n+3) + 2 * f (n+2) ≤ f (n+4)) (n : ℕ) :
    6 * deriv f n ≤ deriv f (n+2) := by
  cases n with
  | zero => norm_num [deriv, h1, h3]
  | succ k =>
    have h : 6 * f (k+2) ≤ f (k+4) := by
      have hh : 2 * f (k+2) ≤ f (k+3) := hd (k+1)
      linarith [hh, hg k]
    unfold deriv
    change 6 * ((↑(k+1 : ℕ) + 1) * f (k+2)) ≤ (↑(k+3 : ℕ) + 1) * f (k+4)
    push_cast
    nlinarith [hf (k+4)]

/-- The nontrivial cycles have generating series S with S' = J.
For n+1, the possible proper positive divisors are at most (n+1)/2.
The d = 0 summand is zero. -/
def J (f : Seq) (n : ℕ) : ℚ :=
  ∑ d ∈ range ((n+1)/2 + 1), if d ∣ n+1 then (d:ℚ) * f d else 0

def S (f : Seq) : Seq
  | 0 => 0
  | n+1 => J f n / (n+1 : ℚ)

theorem partial_weight (f : Seq) (hf : ∀ i, 0 < f i)
    (hd : ∀ n : ℕ, 2 * f (n+1) ≤ f (n+2)) (k : ℕ) :
    (∑ i ∈ range (k+1), (i:ℚ) * f i) ≤ 2 * k * f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    cases k with
    | zero => simp; linarith [hf 1]
    | succ k =>
      have h := mul_le_mul_of_nonneg_left (hd k) (show (0:ℚ) ≤ k+1 by positivity)
      simp only [Nat.cast_add, Nat.cast_one] at *
      linarith [hf (k+2)]

theorem J_bound (f : Seq) (hf : ∀ i, 0 < f i)
    (hd : ∀ n : ℕ, 2 * f (n+1) ≤ f (n+2)) (n : ℕ) :
    J f n ≤ 2 * (↑((n+1)/2 : ℕ) : ℚ) * f ((n+1)/2) := by
  apply le_trans _ (partial_weight f hf hd _)
  unfold J
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact mul_nonneg (by positivity) (hf _).le

theorem iter_growth (f : Seq) (hd : ∀ n : ℕ, 2 * f (n+1) ≤ f (n+2))
    (k : ℕ) (hk : 0 < k) (r : ℕ) :
    (2:ℚ) ^ r * f k ≤ f (k+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hh : 2 * f (k+r) ≤ f (k+r+1) := by
      simpa only [show k+r-1+1 = k+r by omega, show k+r-1+2 = k+r+1 by omega]
        using hd (k+r-1)
    rw [pow_succ, ← Nat.add_assoc]
    linarith

theorem linear_pow (k : ℕ) (hk : 4 ≤ k) :
    2 * (k:ℚ) ≤ (2:ℚ)^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show (k+1)-1 = k-1+1 by omega, pow_succ]
    push_cast
    have hh : (4:ℚ) ≤ k := by exact_mod_cast hk
    linarith

theorem J_le (f : Seq) (h0 : f 0 = 1) (h1 : f 1 = 1)
    (h2 : f 2 = 2) (h3 : f 3 = 5)
    (hf : ∀ i, 0 < f i) (hd : ∀ n : ℕ, 2 * f (n+1) ≤ f (n+2)) (n : ℕ) :
    J f n ≤ f n := by
  by_cases hn : n < 7
  · have h4 : 2 * f 3 ≤ f 4 := hd 2
    have h5 : 2 * f 4 ≤ f 5 := hd 3
    have h6 : 2 * f 5 ≤ f 6 := hd 4
    interval_cases n <;> norm_num [J, sum_range_succ, h0, h1, h2, h3] <;> linarith
  let k := (n+1)/2
  have hk : 4 ≤ k := by unfold k; omega
  have hkn : k ≤ n := by unfold k; omega
  calc
    _ ≤ 2 * (k:ℚ) * f k := J_bound f hf hd n
    _ ≤ (2:ℚ)^(k-1) * f k := mul_le_mul_of_nonneg_right (linear_pow _ hk) (hf _).le
    _ ≤ (2:ℚ)^(n-k) * f k := by
      apply mul_le_mul_of_nonneg_right _ (hf _).le
      exact pow_le_pow_right₀ (by norm_num) (by unfold k; omega)
    _ ≤ f n := by
      simpa only [Nat.add_sub_of_le hkn] using iter_growth f hd k (by omega) (n-k)

theorem S_half (f : Seq) (hf : ∀ i, 0 < f i)
    (hd : ∀ n : ℕ, 2 * f (n+1) ≤ f (n+2)) (n : ℕ) (hn : 4 ≤ n) :
    S f (n+1) ≤ (1/2) * f (n-1) := by
  let k := (n+1)/2
  have hkk : 2*k ≤ n+1 := by unfold k; omega
  have hk : 0 < k := by unfold k; omega
  have hkn : k ≤ n-1 := by unfold k; omega
  have hcmp : f k ≤ (1/2) * f (n-1) := by
    calc
      _ = (1/2) * ((2:ℚ)^1 * f k) := by ring
      _ ≤ (1/2) * ((2:ℚ)^(n-1-k) * f k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by unfold k; omega)) (hf _).le) (by norm_num)
      _ ≤ (1/2) * f (n-1) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [Nat.add_sub_of_le hkn] using iter_growth f hd k hk (n-1-k)
  rw [S, div_le_iff₀ (by positivity), mul_comm]
  exact le_trans (J_bound f hf hd n)
    (mul_le_mul (by exact_mod_cast hkk) hcmp (hf k).le (by positivity))

def x (f : Seq) (n : ℕ) := if n = 0 then 0 else f n
def V (f : Seq) (n : ℕ) := x f n + S f n

theorem V_nonneg (f : Seq) (hf : ∀ i, 0 < f i) (i : ℕ) : 0 ≤ V f i := by
  apply add_nonneg
  · unfold x
    split
    · exact le_rfl
    · exact (hf _).le
  cases i with
  | zero => exact le_rfl
  | succ n =>
    rw [S]
    apply div_nonneg _ (by positivity)
    unfold J
    apply sum_nonneg
    intro k _
    split
    · exact mul_nonneg (by positivity) (hf _).le
    · exact le_rfl

/-- Keep part of the surplus in the marking injection. The worst divisor
term is at degree four, where S₄ = 5/4 and f₂ = 2. -/
theorem marked (f h : Seq) (h1 : f 1 = 1) (h2 : f 2 = 2) (hf : ∀ i, 0 < f i)
    (hd : ∀ n : ℕ, 2 * f (n+1) ≤ f (n+2))
    (hm : ∀ n : ℕ, x f n + (if 3 ≤ n then f (n-2) else 0) ≤ h n) (i : ℕ) :
    V f i + (if 2 ≤ i then 3/8 * x f (i-2) else 0) ≤ h i + (if i = 2 then 1/2 else 0) := by
  have hh := hm i
  by_cases hi : i < 5
  · interval_cases i <;> norm_num [V, x, S, J, sum_range_succ, h1, h2] at hh ⊢ <;> linarith
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i-1, by omega⟩
  rw [V, if_pos (show 2 ≤ n+1 by omega), if_neg (show n+1 ≠ 2 by omega),
      show n+1-2 = n-1 by omega, show x f (n-1) = f (n-1) from if_neg (by omega)]
  rw [if_pos (show 3 ≤ n+1 by omega), show n+1-2 = n-1 by omega] at hh
  linarith [S_half f hf hd n (by omega), hf (n-1)]

/-- After multiplying by d, the retained surplus cancels at least half
of the shifted derivative. Its correction term is paid for by a−q. -/
theorem weighted (v x h d a q : Seq) (hd : ∀ n, 0 < d n)
    (hm : ∀ i : ℕ, v i + (if 2 ≤ i then 3/8 * x (i-2) else 0) ≤
      h i + (if i = 2 then 1/2 else 0))
    (hid : ∀ n, conv h d n + a n = d n)
    (hs : ∀ n, 6 * d n ≤ d (n+2))
    (hx : ∀ n, 2 * conv h d n ≤ 3 * conv x d n)
    (hq : ∀ n, q n ≤ a n) (ha : ∀ n, a n + q (n+2) ≤ a (n+2)) (n : ℕ) :
    conv v d n + q n ≤ c * d n := by
  let r : Seq := fun i => if 2 ≤ i then 3/8 * x (i-2) else 0
  let p : Seq := fun i => if i = 2 then 1/2 else 0
  have hh : conv v d n + conv r d n ≤ conv h d n + conv p d n := by
    unfold conv
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hm i) (hd _).le
  unfold c
  match n with
  | 0 =>
    have er : conv r d 0 = 0 := by simp [conv, r]
    have ep : conv p d 0 = 0 := by simp [conv, p]
    linarith [hid 0, hq 0, hd 0]
  | 1 =>
    have er : conv r d 1 = 0 := by norm_num [conv, sum_range_succ, r]
    have ep : conv p d 1 = 0 := by norm_num [conv, sum_range_succ, p]
    linarith [hid 1, hq 1, hd 1]
  | n+2 =>
    have er : conv r d (n+2) = 3/8 * conv x d n := by
      rw [step, step]
      have e : tail (tail r) = fun i => 3/8 * x i := by funext i; simp [tail, r]
      rw [e]
      simp [r, tail, conv, mul_assoc, mul_sum]
    have ep : conv p d (n+2) = 1/2 * d n := by
      simp [conv, p, ite_mul, sum_ite_eq']
    linarith [hid n, hid (n+2), hs n, hx n, ha n, hq (n+2)]

end KPUpper
