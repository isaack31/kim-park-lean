import Conjectures.KPComplete

/-! Packed exact certificates at orders 0 through 2300. Coefficients occupy
9660 bits. The decoder proves the bound 2^4800 on each input digit before
interpreting the truncated multiplication as an ordinary convolution.
The untrusted elaborator only turns lists of decimal numbers into numerals. -/

namespace KPGrowthWide
open Lean Elab Term in
elab "gwDigits![" ds:num,* "]" : term => do
  let mut v := 0
  for x in ds.getElems.reverse do
    v := (v <<< 9660) + x.getNat
  return mkRawNatLit v

open KPFinite (checks checks_spec evalSum msetTerm groupTerm)
set_option maxHeartbeats 0
set_option maxRecDepth 30000
def bits : Nat := 9660
def N : Nat := 2300
def coeff (u i : Nat) : Nat := (u >>> (bits*i)) % (1 <<< bits)
def cut (u : Nat) : Nat := u % (1 <<< (bits*(N+1)))

/-- The Euler derivative of a series. -/
def deriv (u : Nat) : Nat :=
  evalSum (fun i => (i * coeff u i) <<< (bits*i)) N

/-- a (X^s + X^(2s) + ... + X^(ns)), where s is measured in bits. -/
def repeated (a s : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => (repeated a s n + a) <<< s

/-- Sum of i*uᵢ X^(ik) over i,k ≥ 1 and ik ≤ N. -/
def lambert (u : Nat) : Nat :=
  evalSum (fun i => repeated (i * coeff u i) (bits*i) (N / i)) N

/-- Truncated substitution of X^k for X. Used only for k ≥ 1. -/
def expand (u k : Nat) : Nat :=
  coeff u 0 + evalSum (fun i => coeff u i <<< (bits*(i*k))) (N / k)

/-- Right hand side of j Bⱼ = ∑ₖ F(X^k) Bⱼ₋ₖ. -/
def newton (u : Nat) (b : Nat → Nat) (j : Nat) : Nat :=
  cut (evalSum (fun k => expand u k * b (j-k)) j)

/-- Compute a candidate prefix of group series. Exact division is
checked separately by multiplying the candidate back by j. -/
def build (u : Nat) : Nat → Nat → Nat
 | 0 => fun j => if j == 0 then 1 else 0
 | j+1 => fun k => if k == j+1 then newton u (build u j) (j+1) / (j+1)
                  else build u j k

def small (u : Nat) : Bool :=
  cut u == u && coeff u 0 == 1 &&
  checks (fun i => coeff u i < (1 <<< 4800)) N

def forestsOK (f b : Nat) : Bool :=
  small f && deriv f == cut (f * lambert (b <<< bits))

def groupsOK (m f : Nat) (b : Nat → Nat) : Bool :=
  b 0 == 1 && checks (fun j => small (b j) && j * b j == newton f b j) m

/-- Exact, packed Newton identities and forest derivative for finite m. -/
def FiniteRows (m f : Nat) (b : Nat → Nat) : Prop :=
  small f = true ∧ deriv f = cut (f * lambert (b m <<< bits)) ∧ b 0 = 1 ∧
  ∀ j, 1 ≤ j → j ≤ m → small (b j) = true ∧ j * b j = newton f b j

/-- Exact, packed derivatives for unrestricted groups. The Lambert sum
omits the constant term of f, as required for nonempty forests. -/
def UnrestrictedRows (f b : Nat) : Prop :=
  small f = true ∧ deriv f = cut (f * lambert (b <<< bits)) ∧
  small b = true ∧ deriv b = cut (b * lambert f)

theorem finite_spec {m f : Nat} {b : Nat → Nat}
    (h : forestsOK f (b m) = true) (g : groupsOK m f b = true) :
    FiniteRows m f b := by
  simp only [forestsOK, groupsOK, Bool.and_eq_true, beq_iff_eq] at h g
  refine ⟨h.1, h.2, g.1, ?_⟩
  intro j hj hj'
  simpa only [Bool.and_eq_true, beq_iff_eq] using checks_spec g.2 j hj hj'

theorem small_zero {u : ℕ} (h : small u = true) : coeff u 0 = 1 := by
  simp only [small, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

namespace Decode

def X : ℕ := 2 ^ bits
def L : ℕ := 2 ^ 4800

lemma pos : 0 < X := by decide +kernel

lemma coeff_eq (u i : ℕ) : coeff u i = u / X^i % X := by
  simp [coeff, X, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, pow_mul]

private lemma cut_aux (u b n : ℕ) : u % (1 <<< (b*n)) = u % (2^b)^n := by
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]

lemma cut_eq (u : ℕ) : cut u = u % X^(N+1) := by
  unfold cut X; exact cut_aux u bits (N+1)

lemma left (u i : ℕ) : (u <<< (bits*i)) = u * X^i := by
  simp [X, Nat.shiftLeft_eq, pow_mul]

def pack (a : ℕ → ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 => pack a k + X^k * a k

lemma pack_coeff (u k : ℕ) : pack (coeff u) k = u % X^k := by
  induction k with
  | zero => simp [pack, Nat.mod_one]
  | succ k ih => rw [pack, ih, coeff_eq, pow_succ, Nat.mod_mul]

def Rep (u : ℕ) (a : ℕ → ℕ) := ∀ k ≤ N+1, u ≡ pack a k [MOD X^k]

lemma rep (u : ℕ) : Rep u (coeff u) := by
  intro k _
  rw [pack_coeff]
  exact (Nat.mod_modEq _ _).symm

lemma Rep.digit {u a} (h : Rep u a) (bd : ∀ i ≤ N, a i < X) {n : ℕ} (hn : n ≤ N) :
    coeff u n = a n := by
  have pk : ∀ k ≤ N+1, pack a k < X^k := by
    intro k hk
    induction k with
    | zero => simp [pack]
    | succ k ih =>
      rw [pack, pow_succ]
      calc
        _ < X^k + X^k * a k := Nat.add_lt_add_right (ih (by omega)) _
        _ = X^k * (a k + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (bd k (by omega))
  have eq := h (n+1) (by omega)
  rw [Nat.ModEq, Nat.mod_eq_of_lt (pk (n+1) (by omega))] at eq
  rw [coeff_eq, ← Nat.mod_mul_right_div_self, ← pow_succ, eq, pack,
    Nat.add_mul_div_left _ _ (pow_pos pos _), Nat.div_eq_of_lt (pk n (by omega)), zero_add]

lemma zero : Rep 0 (fun _ => 0) := by
  intro k _
  have : pack (fun _ => 0) k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [pack, ih (by omega)]
  rw [this]

lemma Rep.cut' {u a} (h : Rep u a) : Rep (cut u) a := by
  intro k hk
  rw [cut_eq]
  exact ((Nat.mod_modEq u (X^(N+1))).of_dvd (pow_dvd_pow X hk)).trans (h k hk)

lemma Rep.add {u v a b} (h : Rep u a) (g : Rep v b) :
    Rep (u+v) (fun n => a n + b n) := by
  intro k hk
  have eq : pack (fun n => a n + b n) k = pack a k + pack b k := by
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [pack, ih, pack, pack]; ring
  rw [eq]
  exact (h k hk).add (g k hk)

lemma Rep.scale {u a} (h : Rep u a) (c : ℕ) :
    Rep (c*u) (fun n => c * a n) := by
  intro k hk
  have eq : pack (fun n => c * a n) k = c * pack a k := by
    clear hk
    induction k with
    | zero => simp [pack]
    | succ k ih => rw [pack, ih, pack]; ring
  rw [eq]
  exact (h k hk).mul_left c

def shift (a : ℕ → ℕ) (d n : ℕ) := if d ≤ n then a (n-d) else 0

lemma pack_short (a : ℕ → ℕ) {d k : ℕ} (h : k ≤ d) : pack (shift a d) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pack, ih (by omega), shift, show ¬ d ≤ k by omega]

lemma pack_shift (a : ℕ → ℕ) (d k : ℕ) :
    pack (shift a d) (d+k) = X^d * pack a k := by
  induction k with
  | zero => simp [pack_short, pack]
  | succ k ih =>
    rw [← Nat.add_assoc, pack, ih, pack, pow_add]
    simp only [shift, Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
    ring

lemma Rep.shift' {u a} (h : Rep u a) (d : ℕ) :
    Rep (u * X^d) (shift a d) := by
  intro k hk
  by_cases kd : k ≤ d
  · rw [pack_short a kd]
    exact Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow X kd).trans (dvd_mul_left _ _))
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ k by omega)
  rw [pack_shift, pow_add, mul_comm u]
  exact (h l (by omega)).mul_left' _

lemma Rep.coef_shift {u d n : ℕ} (hn : n ≤ N) (hd : d ≤ n) :
    coeff (u * X^d) n = coeff u (n-d) := by
  rw [((rep u).shift' d).digit _ hn]
  · simp [shift, hd]
  intro i _
  unfold shift
  split
  · rw [coeff_eq]
    exact Nat.mod_lt _ pos
  · exact pos

lemma sum_rep {u : ℕ → ℕ} {a : ℕ → ℕ → ℕ} {m : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ m → Rep (u i) (a i)) :
    Rep (evalSum u m) (fun n => evalSum (fun i => a i n) m) := by
  induction m with
  | zero => exact zero
  | succ m ih => exact (ih (fun i hi hi' => h i hi (by omega))).add (h (m+1) (by omega) le_rfl)


lemma Rep.ext {u : ℕ} {a b : ℕ → ℕ} (h : Rep u a) (eq : ∀ i ≤ N, a i = b i) :
    Rep u b := by
  intro k hk
  have e : pack a k = pack b k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pack, pack, ih (by omega), eq k (by omega)]
  rw [← e]
  exact h k hk

lemma sum_eq {f g : ℕ → ℕ} {m : ℕ} (eq : ∀ i, 1 ≤ i → i ≤ m → f i = g i) :
    evalSum f m = evalSum g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [evalSum, evalSum, ih (fun i hi hi' => eq i hi (by omega)), eq (m+1) (by omega) le_rfl]

lemma sum_limit {f g : ℕ → ℕ} {m n : ℕ} (le : n ≤ m)
    (eq : ∀ i, 1 ≤ i → i ≤ m → f i = if i ≤ n then g i else 0) :
    evalSum f m = evalSum g n := by
  induction m, le using Nat.le_induction with
  | base => exact sum_eq fun i hi hi' => (eq i hi hi').trans (if_pos hi')
  | succ m hm ih =>
    rw [evalSum, eq (m+1) (by omega) le_rfl, if_neg (by omega), add_zero]
    exact ih fun i hi hi' => eq i hi (by omega)

lemma sum_bound {f : ℕ → ℕ} {m M c : ℕ} (hm : m ≤ M)
    (bd : ∀ i, 1 ≤ i → i ≤ m → f i ≤ c) :
    evalSum f m ≤ M*c := by
  apply le_trans _ (Nat.mul_le_mul_right c hm)
  clear hm
  induction m with
  | zero => simp [evalSum]
  | succ m ih =>
    rw [evalSum, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi hi' => bd i hi (by omega))) (bd _ (by omega) le_rfl)

lemma small_bound {u : ℕ} (h : small u = true) : ∀ i ≤ N, coeff u i ≤ L := by
  intro i hi
  by_cases ii : i = 0
  · rw [ii, small_zero h]; decide +kernel
  simp only [small, Bool.and_eq_true] at h
  have hh := of_decide_eq_true (checks_spec h.2 i (by omega) hi)
  simpa only [Nat.shiftLeft_eq, one_mul, L] using hh.le

lemma scale_digit {u : ℕ} (h : small u = true) {c : ℕ} (hc : c ≤ N)
    {n : ℕ} (hn : n ≤ N) : coeff (c * u) n = c * coeff u n := by
  apply ((rep u).scale c).digit _ hn
  intro i hi
  exact lt_of_le_of_lt (Nat.mul_le_mul hc (small_bound h i hi))
    (show N * L < X by decide +kernel)

def single (c n : ℕ) := if n = 0 then c else 0

lemma rep_single (c : ℕ) : Rep c (single c) := by
  intro k hk
  cases k with
  | zero => simp [Nat.ModEq, pack, Nat.mod_one]
  | succ k =>
    have e : pack (single c) (k+1) = c := by
      clear hk
      induction k with
      | zero => simp [pack, single]
      | succ k ih => rw [pack,ih]; simp [single]
    rw [e]

lemma deriv_digit {f : ℕ} (h : small f = true) {n : ℕ} (hn : n ≤ N) :
    coeff (deriv f) n = n * coeff f n := by
  have rr : Rep (deriv f) (fun n => n * coeff f n) := by
    have rr' : Rep (deriv f) (fun n => evalSum (fun i => shift (single (i*coeff f i)) i n) N) := by
      unfold deriv
      apply sum_rep (a := fun i n => shift (single (i*coeff f i)) i n)
      intro i _ _
      rw [left]
      exact (rep_single _).shift' _
    apply rr'.ext
    intro k hk
    have er : evalSum (fun i => shift (single (i*coeff f i)) i k) N =
        evalSum (fun i => if i = k then i*coeff f i else 0) k := by
      apply sum_limit hk
      intro i hi hi'
      unfold shift single
      split
      · rw [if_congr (show k-i = 0 ↔ i = k by omega) rfl rfl]
      · rfl
    rw [er]
    cases k with
    | zero => simp [evalSum]
    | succ k =>
      rw [evalSum, if_pos rfl]
      have ez : evalSum (fun i => if i = k+1 then i*coeff f i else 0) k = evalSum (fun _ => 0) 0 :=
        sum_limit (Nat.zero_le k) (fun i _ hi => by simp [show i ≠ k+1 by omega])
      rw [ez, evalSum, zero_add]
  apply rr.digit _ hn
  intro i hi
  exact lt_of_le_of_lt (Nat.mul_le_mul hi (small_bound h i hi))
    (show N * L < X by decide +kernel)

lemma sum_mul (f : ℕ → ℕ) (u m : ℕ) :
    u * evalSum f m = evalSum (fun i => u * f i) m := by
  induction m with
  | zero => simp [evalSum]
  | succ m ih => rw [evalSum, evalSum, mul_add, ih]

lemma repeated_eq (a i m : ℕ) :
    repeated a (bits*i) m = evalSum (fun k => a * X^(i*k)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [repeated, ih, left, evalSum]
    have aux (n : ℕ) : (evalSum (fun k => a * X^(i*k)) n + a) * X^i =
        evalSum (fun k => a * X^(i*k)) n + a * X^(i*(n+1)) := by
      induction n with
      | zero => simp [evalSum]
      | succ n ih' =>
        rw [evalSum, add_right_comm, add_mul, ih', Nat.mul_succ i (n+1), pow_add, mul_assoc]
    exact aux m

lemma rep_multiple (v c : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    Rep (v * repeated c (bits*i) (N/i))
        (fun n => evalSum (fun k => c * coeff v (n-i*k)) (n/i)) := by
  rw [repeated_eq, sum_mul]
  have rr : Rep (evalSum (fun k => v * (c * X^(i*k))) (N/i))
      (fun n => evalSum (fun k => shift (fun t => c * coeff v t) (i*k) n) (N/i)) := by
    apply sum_rep (a := fun k => shift (fun t => c * coeff v t) (i*k))
    intro k _ _
    rw [← mul_assoc, mul_comm v]
    exact ((rep v).scale c).shift' _
  apply rr.ext
  intro n hn
  apply sum_limit (Nat.div_le_div_right hn)
  intro k _ _
  simp only [shift, Nat.le_div_iff_mul_le hi, mul_comm k i]

lemma rep_lambert (v u : ℕ) :
    Rep (v * lambert u) (msetTerm (coeff u) (coeff v)) := by
  rw [lambert, sum_mul]
  have rr : Rep (evalSum (fun i => v * repeated (i * coeff u i) (bits*i) (N/i)) N)
      (fun n => evalSum (fun i =>
        evalSum (fun k => i * coeff u i * coeff v (n-i*k)) (n/i)) N) := by
    apply sum_rep (a := fun i n => evalSum (fun k => i * coeff u i * coeff v (n-i*k)) (n/i))
    intro i hi _
    exact rep_multiple _ _ hi
  apply rr.ext
  intro n hn
  apply sum_limit hn
  intro i hi _
  split
  · rfl
  · rw [Nat.div_eq_of_lt (by omega), evalSum]

lemma mset_coeff {u v : ℕ} {w : ℕ → ℕ} (hv : small v = true)
    (hu : ∀ i, 1 ≤ i → i ≤ N → coeff u i = w i) (bd : ∀ i, 1 ≤ i → i ≤ N → w i ≤ L)
    (eq : deriv v = cut (v * lambert u)) {n : ℕ} (hn : n ≤ N) :
    n * coeff v n = msetTerm w (coeff v) n := by
  have rr : Rep (cut (v * lambert u)) (msetTerm w (coeff v)) := by
    apply (rep_lambert v u).cut'.ext
    intro k hk
    apply sum_eq
    intro i hi hi'
    rw [hu i hi (by omega)]
  rw [← deriv_digit hv hn, eq]
  apply rr.digit _ hn
  intro k hk
  apply lt_of_le_of_lt _ (show N * (N * (N * L * L)) < X by decide +kernel)
  apply sum_bound hk
  intro i hi hi'
  apply sum_bound ((Nat.div_le_self k i).trans hk)
  intro j _ _
  exact Nat.mul_le_mul (Nat.mul_le_mul (hi'.trans hk) (bd i hi (hi'.trans hk)))
    (small_bound hv _ ((Nat.sub_le _ _).trans hk))

lemma forest_coeff {f b : ℕ} (hf : small f = true) (hb : small b = true)
    (eq : deriv f = cut (f * lambert (b <<< bits))) {n : ℕ} (hn : n ≤ N) :
    n * coeff f n = msetTerm (fun i => coeff b (i-1)) (coeff f) n := by
  refine mset_coeff hf ?_ ?_ eq hn
  · intro i hi hi'
    rw [show (b <<< bits) = b * X^1 by simp [Nat.shiftLeft_eq, X]]
    exact Rep.coef_shift hi' hi
  · intro i _ hi
    exact small_bound hb _ ((Nat.sub_le _ _).trans hi)

lemma rep_expand (u v : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Rep (expand u k * v) (fun n => coeff u 0 * coeff v n +
      evalSum (fun i => coeff u i * coeff v (n-i*k)) (n/k)) := by
  rw [expand, add_mul, mul_comm (evalSum _ _) v, sum_mul]
  apply ((rep v).scale (coeff u 0)).add
  have rr : Rep (evalSum (fun i => v * (coeff u i <<< (bits*(i*k)))) (N/k))
      (fun n => evalSum (fun i => shift (fun t => coeff u i * coeff v t) (i*k) n) (N/k)) := by
    apply sum_rep (a := fun i => shift (fun t => coeff u i * coeff v t) (i*k))
    intro i _ _
    rw [left, ← mul_assoc, mul_comm v]
    exact ((rep v).scale _).shift' _
  apply rr.ext
  intro n hn
  apply sum_limit (Nat.div_le_div_right hn)
  intro i _ _
  simp only [shift, Nat.le_div_iff_mul_le hk]

lemma rep_newton (f : ℕ) (b : ℕ → ℕ) (j : ℕ) :
    Rep (newton f b j) (groupTerm (coeff f) (fun r => coeff (b r)) j) := by
  unfold newton groupTerm
  apply Rep.cut'
  apply sum_rep (a := fun k n => coeff f 0 * coeff (b (j-k)) n +
    evalSum (fun i => coeff f i * coeff (b (j-k)) (n-i*k)) (n/k))
  intro k hk _
  exact rep_expand f _ hk

lemma newton_coeff {f : ℕ} {b : ℕ → ℕ} {j : ℕ} (hf : small f = true)
    (hb : ∀ i ≤ j, small (b i) = true) (hj : j ≤ 18)
    (eq : j * b j = newton f b j) {n : ℕ} (hn : n ≤ N) :
    j * coeff (b j) n = groupTerm (coeff f) (fun r => coeff (b r)) j n := by
  rw [← scale_digit (hb j le_rfl) (hj.trans (show 18 ≤ N by decide)) hn, eq]
  apply (rep_newton f b j).digit _ hn
  intro s hs
  apply lt_of_le_of_lt _ (show 18 * (L * L + N * (L * L)) < X by decide +kernel)
  apply sum_bound hj
  intro k _ _
  have bound := small_bound (hb (j-k) (Nat.sub_le _ _))
  apply Nat.add_le_add (Nat.mul_le_mul (small_bound hf _ (Nat.zero_le _)) (bound _ hs))
  apply sum_bound ((Nat.div_le_self s k).trans hs)
  intro i _ hi
  exact Nat.mul_le_mul (small_bound hf _ ((hi.trans (Nat.div_le_self _ _)).trans hs))
    (bound _ ((Nat.sub_le _ _).trans hs))

end Decode

open Decode

variable {m f : ℕ} {b : ℕ → ℕ}

theorem FiniteRows.small_group (h : FiniteRows m f b) {j : ℕ} (hj : j ≤ m) :
    small (b j) = true := by
  by_cases h0 : j = 0
  · rw [h0, h.2.2.1]
    decide +kernel
  · exact (h.2.2.2 j (by omega) hj).1

theorem FiniteRows.forest (h : FiniteRows m f b) (_hm : 1 ≤ m) {n : ℕ} (hn : n ≤ N) :
    n * coeff f n = msetTerm (fun i => coeff (b m) (i-1)) (coeff f) n :=
  forest_coeff h.1 (h.small_group le_rfl) h.2.1 hn

theorem FiniteRows.group (h : FiniteRows m f b) (hm : m ≤ 18) {j n : ℕ}
    (hj : 1 ≤ j) (hjm : j ≤ m) (hn : n ≤ N) :
    j * coeff (b j) n = groupTerm (coeff f) (fun r => coeff (b r)) j n :=
  newton_coeff h.1 (fun _ hi => h.small_group (hi.trans hjm)) (hjm.trans hm)
    (h.2.2.2 j hj hjm).2 hn

theorem UnrestrictedRows.forest {b : ℕ} (h : UnrestrictedRows f b) {n : ℕ} (hn : n ≤ N) :
    n * coeff f n = msetTerm (fun i => coeff b (i-1)) (coeff f) n :=
  forest_coeff h.1 h.2.2.1 h.2.1 hn

theorem UnrestrictedRows.groups {b : ℕ} (h : UnrestrictedRows f b) {n : ℕ} (hn : n ≤ N) :
    n * coeff b n = msetTerm (coeff f) (coeff b) n :=
  mset_coeff h.2.2.1 (fun _ _ _ => rfl) (fun i _ hi => small_bound h.1 i hi) h.2.2.2 hn


def stepOK (fl bl fu bu n : Nat) : Bool :=
  let fp := coeff fl (n-1)
  let bp := coeff bl (n-1)
  let fq := coeff fl n
  let bq := coeff bl n
  let gp := coeff fu (n-1)
  let ap := coeff bu (n-1)
  let gq := coeff fu n
  let aq := coeff bu n
  decide (0 < fp ∧ 0 < fq ∧
    100 * n^2 * (ap * gq) + gq * fp < 100 * n^2 * (bq * fp) ∧
    n^2 * (aq * gp) < n^2 * (bp * fq) + 20 * (fq * gp))

def increases (fl bl fu bu : Nat) : Bool :=
  checks (fun i => stepOK fl bl fu bu (i+1)) (N-1)
end KPGrowthWide
