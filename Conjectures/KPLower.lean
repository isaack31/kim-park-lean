import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! Lower bound for Kim–Park, Conjecture 4.2.
We work with natural coefficients. Products below are finite Cauchy sums.
The input identities and inequalities are collected in `Model`. -/
namespace KPLower
open Finset
abbrev Seq := ℕ → ℕ
def C (u v : Seq) (n : ℕ) := ∑ i ∈ range (n+1), u i * v (n-i)
def tail (u : Seq) : Seq := fun i => u (i+1)
def E : Seq | 0 => 1 | _+1 => 0
def Z (u : Seq) : Seq | 0 => 0 | n+1 => u n
def D (u : Seq) : Seq := fun n => (n+1) * u (n+1)
def X (u : Seq) : Seq := Z (tail u)
def diag (u : Seq) : Seq := fun n => if n % 2 = 0 then u (n / 2) else 0
def W (u : Seq) : Seq := fun n => (n+1) * u n
def H (F P : Seq) : Seq := C F (Z P)
def A (F B Q R : Seq) : Seq := C F (fun i => B i + Z Q i + R i)

theorem comm (u v : Seq) (n) : C u v n = C v u n := by
  unfold C
  rw [← sum_range_reflect (fun i => u i * v (n-i))]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  simp only [Nat.add_sub_cancel, show n - (n-i) = i by omega, mul_comm]

@[simp] theorem C_zero (u v : Seq) : C u v 0 = u 0 * v 0 := by simp [C]

theorem step (u v : Seq) (n) :
    C u v (n+1) = C (tail u) v n + u 0 * v (n+1) := by
  unfold C
  rw [sum_range_succ']
  simp [tail]

theorem distribute (u v w : Seq) (a n : ℕ) :
    C (fun i => u i + a * v i) w n = C u w n + a * C v w n := by
  simp [C, add_mul, mul_assoc, sum_add_distrib, mul_sum]

theorem assoc (u v w : Seq) (n) :
    C (C u v) w n = C u (C v w) n := by
  induction n generalizing u with
  | zero => simp [mul_assoc]
  | succ n ih =>
    have h : tail (C u v) = fun i => C (tail u) v i + u 0 * tail v i :=
      funext fun _ => step _ _ _
    rw [step, h, distribute, ih, step u, step v, C_zero]
    ring

theorem C_add (u v w : Seq) (n) :
    C (fun i => u i + v i) w n = C u w n + C v w n := by
  simp [C, add_mul, sum_add_distrib]

theorem C_add' (u v w : Seq) (n) :
    C u (fun i => v i + w i) n = C u v n + C u w n := by
  rw [comm, C_add, comm v, comm w]

theorem C_smul (u v : Seq) (k n : ℕ) :
    C u (fun i => k * v i) n = k * C u v n := by
  simp only [C, mul_sum, mul_left_comm (u _) k]

theorem C_mono {u v : Seq} (h : ∀ i, u i ≤ v i) (w : Seq) (n) :
    C u w n ≤ C v w n := by
  exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h i)

theorem C_mono' (w : Seq) {u v : Seq} (h : ∀ i, u i ≤ v i) (n) :
    C w u n ≤ C w v n := by
  rw [comm, comm w v]
  exact C_mono h w n

@[simp] theorem C_E (v : Seq) (n) : C E v n = v n := by
  cases n with
  | zero => simp [E]
  | succ n => rw [step]; simp [C, tail, E]

@[simp] theorem C_Z (u v : Seq) (n) : C (Z u) v n = Z (C u v) n := by
  cases n with
  | zero => simp [Z]
  | succ n => rw [step]; simp [show tail (Z u) = u by rfl, Z]

theorem C_Z' (u v : Seq) (n) : C u (Z v) n = Z (C u v) n := by
  rw [comm, C_Z, show C v u = C u v from funext (comm v u)]

theorem D_Z (u : Seq) (n) : D (Z u) n = u n + Z (D u) n := by
  cases n <;> simp [D, Z]; ring

theorem decompose (F : Seq) (f0 : F 0 = 1) : F = fun i => E i + X F i := by
  funext i
  cases i <;> simp [f0, E, X, tail, Z]

theorem split_left (F T : Seq) (f0 : F 0 = 1) (n) :
    C F T n = T n + C (X F) T n := by
  calc
    _ = C (fun i => E i + X F i) T n := congrArg (fun u => C u T n) (decompose F f0)
    _ = _ := by rw [C_add, C_E]

theorem weighted (F : Seq) (n) : 2 * C F (W F) n = (n+2) * C F F n := by
  rw [two_mul, comm F (W F) n]
  conv_lhs => rhs; rw [comm]
  unfold C W
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : i + 1 + (n-i+1) = n+2 := by omega
  calc
    _ = (i + 1 + (n-i+1)) * (F i * F (n-i)) := by ring
    _ = _ := by rw [he]

/-- Initial coefficients, derivative identities, and coefficientwise combinatorial bounds.
`P` is the group series for at most m−1 nonempty groups, `B` for at most m.
The full tree series is `Z B`. -/
structure Model (F B P Q R : Seq) : Prop where
  f0 : F 0 = 1
  b0 : B 0 = 1
  incl : ∀ i, P i ≤ B i
  forestPairs : ∀ i, 2 * E i + 2 * X F i + C (X F) (X F) i + diag (X F) i ≤ 2 * P i
  treePairs : ∀ i, 2 * Z B i + C (Z B) (Z B) i + diag (Z B) i ≤ 2 * X F i
  triples : ∀ i, C F (C F F) i ≤ 6 * B i
  dF : ∀ i, D F i = C F (fun j => D (Z B) j + R j) i
  dB : ∀ i, D B i = C P (D F) i + Q i
  boundR : ∀ i, R i ≤ F i
  boundQ : ∀ i, Q i ≤ C F B i

variable {F B P Q R : Seq}

theorem tree_le_X (M : Model F B P Q R) (n) : Z B n ≤ X F n := by
  have := M.treePairs n
  omega

theorem tree_le (M : Model F B P Q R) (n) : Z B n ≤ F n := by
  have h := tree_le_X M n
  have he : F n = E n + X F n := congrFun (decompose F M.f0) n
  omega

theorem square (M : Model F B P Q R) (n) : C F F n ≤ 2 * B n := by
  have h := M.forestPairs n
  have h' := M.incl n
  have he : F n = E n + X F n := congrFun (decompose F M.f0) n
  rw [split_left F F M.f0, comm (X F) F, split_left F (X F) M.f0]
  omega

/-- Twice a mixed product is at most the sum of the squares when T ≤ X. -/
theorem mixed {T U : Seq} (h : ∀ i, T i ≤ U i) (n) :
    2 * C U T n ≤ C U U n + C T T n := by
  rw [two_mul]
  conv_lhs => rhs; rw [comm]
  unfold C
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (h i)
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (h (n-i))
  rw [ha, hb]
  nlinarith

theorem diag_two (M : Model F B P Q R) (n) :
    2 * Z (Z E) n ≤ diag (Z B) n + diag (X F) n := by
  have h := tree_le_X M 1
  have h' : Z B 1 = 1 := M.b0
  match n with
  | 0 => simp [Z]
  | 1 => simp [Z]
  | 2 => simp only [diag, Nat.reduceMod, Nat.reduceDiv, if_true]
         change 2 * 1 ≤ Z B 1 + X F 1
         omega
  | n+3 => simp [Z, E]

theorem H_le (M : Model F B P Q R) (n) :
    H F P n ≤ C F (Z B) n := by
  refine C_mono' F (u := Z P) ?_ n
  intro i
  cases i with
  | zero => exact le_rfl
  | succ i => exact M.incl i

/-- The derivative identities imply (1−H)F′ = A. -/
theorem derivative_balance (M : Model F B P Q R) (n) :
    D F n = C (H F P) (D F) n + A F B Q R n := by
  have ht : (fun i => D (Z B) i + R i) =
      fun i => C (Z P) (D F) i + (B i + Z Q i + R i) := by
    funext i
    rw [D_Z, C_Z]
    cases i with
    | zero => simp [Z]
    | succ i => simp only [Z, M.dB]; omega
  unfold H A
  rw [M.dF n, ht, C_add', assoc]

/-- The product rule for ordinary generating series. -/
theorem D_mul (u v : Seq) (n) :
    D (C u v) n = C (D u) v n + C u (D v) n := by
  unfold D C
  rw [mul_sum]
  have h : ∀ i ∈ range (n+2), (n+1) * (u i * v (n+1-i)) =
      i * u i * v (n+1-i) + u i * ((n+1-i)*v (n+1-i)) := by
    intro i hi
    have := mem_range.mp hi
    calc
      _ = (i+(n+1-i)) * (u i * v (n+1-i)) := by rw [show i+(n+1-i)=n+1 by omega]
      _ = _ := by ring
  rw [sum_congr rfl h, sum_add_distrib, sum_range_succ']
  conv_lhs => rhs; rw [sum_range_succ]
  simp only [Nat.succ_sub_succ_eq_sub, zero_mul, add_zero, Nat.sub_self, mul_zero]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show n+1-i=n-i+1 by have := mem_range.mp hi; omega]

theorem D_square (u : Seq) (n) : D (C u u) n = 2 * C u (D u) n := by
  rw [D_mul, comm (D u), two_mul]

/-- Add the disconnected forests obtained by adjoining two isolated vertices.
This is the only strengthening of the pair count needed for the lower bound. -/
def ExtraPairs (F B : Seq) : Prop :=
  ∀ i, 2 * Z B i + C (Z B) (Z B) i + diag (Z B) i + 2 * Z (Z (X F)) i ≤ 2 * X F i

theorem group_slack_F (M : Model F B P Q R) (extra : ExtraPairs F B) (n) :
    E n + H F P n + Z (Z F) n ≤ P n := by
  have h := H_le M n
  rw [split_left F (Z B) M.f0] at h
  have hf := M.forestPairs n
  have ht := extra n
  have hd := diag_two M n
  have hm := mixed (tree_le_X M) n
  have he : Z (Z F) n = Z (Z E) n + Z (Z (X F)) n := by
    match n with
    | 0 | 1 => rfl
    | k+2 => exact congrFun (decompose F M.f0) k
  omega

theorem derivative_lower_F (M : Model F B P Q R) (extra : ExtraPairs F B) (n) :
    2 * D F (n+2) + C F (D F) n ≤ D B (n+2) + A F B Q R (n+2) := by
  have hl := C_mono (group_slack_F M extra) (D F) (n+2)
  change C (fun i => E i + H F P i + Z (Z F) i) (D F) (n+2) ≤ _ at hl
  rw [C_add, C_add, C_E, C_Z] at hl
  simp only [Z, C_Z] at hl
  have h := derivative_balance M (n+2)
  have h' := M.dB (n+2)
  omega

/-- Since H ≥ F−1 and A ≥ F², we have FF′+F² ≤ 2F′. -/
theorem product_bound (M : Model F B P Q R) (mark : ∀ i, X F i ≤ H F P i) (n) :
    C F (D F) n + C F F n ≤ 2 * D F n := by
  have ha : C F F n ≤ A F B Q R n := by
    apply C_mono'
    intro i
    have := M.forestPairs i
    have := M.incl i
    have := congrFun (decompose F M.f0) i
    omega
  have hb := derivative_balance M n
  have hx := C_mono mark (D F) n
  rw [split_left F (D F) M.f0]
  omega

theorem square_four (M : Model F B P Q R) (mark : ∀ i, X F i ≤ H F P i) (n) :
    C F F n ≤ 4 * F n := by
  cases n with
  | zero => simp [M.f0]
  | succ n =>
    have h := product_bound M mark n
    have h' := D_square F n
    refine Nat.le_of_mul_le_mul_left (c := n+1) ?_ (by omega)
    unfold D at h h'
    linarith only [h, h', Nat.zero_le (C F F n)]

theorem cube_three (M : Model F B P Q R) (mark : ∀ i, X F i ≤ H F P i) (n) :
    C F (C F F) n ≤ 3 * C F F n := by
  cases n with
  | zero => simp [M.f0]
  | succ n =>
    have h := C_mono' F (u := C F (D F)) (v := fun i => 2 * D F i)
      (fun i => (Nat.le_add_right _ _).trans (product_bound M mark i)) n
    rw [C_smul] at h
    have h' := D_mul F (C F F) n
    rw [comm (D F), assoc, show D (C F F) = fun i => 2 * C F (D F) i from
        funext (D_square F), C_smul] at h'
    have h'' := D_square F n
    refine Nat.le_of_mul_le_mul_left (c := n+1) ?_ (by omega)
    unfold D at h h' h''
    linarith only [h, h', h'']

/-- Since zQ ≤ FT ≤ (F²−1)/2, the entire correction A is at most 5F². -/
theorem A_five (M : Model F B P Q R) (mark : ∀ i, X F i ≤ H F P i)
    (upper : ∀ i, B i < 3 * F i) (n) :
    A F B Q R n ≤ 5 * C F F n := by
  have hz : ∀ i, 2 * Z Q i ≤ C F F i := by
    intro i
    have h : Z Q i ≤ C F (Z B) i := by
      rw [C_Z']
      cases i with
      | zero => exact le_rfl
      | succ i => exact M.boundQ i
    rw [split_left F (Z B) M.f0] at h
    rw [split_left F F M.f0, comm (X F) F, split_left F (X F) M.f0]
    have := congrFun (decompose F M.f0) i
    have := M.treePairs i
    have := mixed (tree_le_X M) i
    omega
  have hq := C_mono' F (u := fun i => 2 * Z Q i) hz n
  rw [C_smul] at hq
  have hb : ∀ i, B i + 2 * E i ≤ 3 * F i := by
    intro i
    cases i with
    | zero => simp [M.b0, M.f0, E]
    | succ i => simpa [E] using (upper (i+1)).le
  have hf := C_mono' F (u := fun i => B i + 2 * E i) (v := fun i => 3 * F i) hb n
  rw [C_add', C_smul, comm F E, C_E, C_smul] at hf
  have hr := C_mono' F M.boundR n
  have hs := square_four M mark n
  have hc := cube_three M mark n
  unfold A
  rw [C_add', C_add']
  omega

/-- Apply the weighted-product estimate directly to the square. -/
theorem growth_square (M : Model F B P Q R) (mark : ∀ i, X F i ≤ H F P i)
    (upper : ∀ i, B i < 3 * F i) (n) :
    (n+1) * C F F (n+1) ≤ (6*n + 14) * C F F n := by
  have ht : ∀ i, D (Z B) i ≤ 3 * W F i := by
    intro i
    change (i+1) * B i ≤ 3 * ((i+1) * F i)
    rw [mul_left_comm 3]
    exact Nat.mul_le_mul_left _ (upper i).le
  have hd := M.dF n
  rw [C_add'] at hd
  have hw := C_mono' F (u := D (Z B)) (v := fun i => 3 * W F i) ht n
  rw [C_smul] at hw
  have hr := C_mono' F M.boundR n
  have hp := product_bound M mark n
  have hs := D_square F n
  unfold D at hd hw hp hs
  linarith only [hd, hw, hr, hp, hs, weighted F n]

theorem large64 (M : Model F B P Q R) (extra : ExtraPairs F B)
    (mark : ∀ i, X F i ≤ H F P i) (upper : ∀ i, B i < 3 * F i)
    (j : ℕ) (hj : 64 ≤ j) : 2 * F j < B j := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n+3 := ⟨j-3, by omega⟩
  have h := derivative_lower_F M extra n
  have hs := D_square F n
  have ha := A_five M mark upper (n+2)
  have hg := growth_square M mark upper (n+1)
  have hp : 0 < C F F (n+1) := by
    rw [split_left F F M.f0]
    have := upper (n+1)
    omega
  have hn : 10 * (6*(n+1)+14) < (n+1)*(n+2) := by nlinarith
  have hl := Nat.mul_lt_mul_of_pos_right hn hp
  have hlt : 10 * C F F (n+2) < (n+1) * C F F (n+1) := by
    refine Nat.lt_of_mul_lt_mul_left (a := n+2) ?_
    linarith only [hg, hl]
  unfold D at h hs
  have hb : (n+3) * (2 * F (n+3)) < (n+3) * B (n+3) := by
    linarith only [h, hs, ha, hlt]
  exact Nat.lt_of_mul_lt_mul_left hb


theorem lower (M : Model F B P Q R) (extra : ExtraPairs F B)
    (mark : ∀ i, X F i ≤ H F P i) (upper : ∀ i, B i < 3 * F i)
    (check : ∀ j, 11 ≤ j → j ≤ 63 → 2 * F j < B j) (j : ℕ) (hj : 11 ≤ j) :
    2 * F j < B j := by
  by_cases h : j ≤ 63
  · exact check j hj h
  · exact large64 M extra mark upper j (by omega)

end KPLower
namespace KPLower
variable {F B P Q R : Seq}

/-- The weighted Cauchy sum bounds F′ in units of F². -/
theorem derivative_scaled (M : Model F B P Q R)
    (upper : ∀ i, 500 * B i < 1417 * F i) (n) :
    1000 * D F n ≤ (1417 * (n+2) + 1000) * C F F n := by
  have ht : ∀ i, 500 * D (Z B) i ≤ 1417 * W F i := by
    intro i
    change 500 * ((i+1) * B i) ≤ 1417 * ((i+1) * F i)
    rw [mul_left_comm 500, mul_left_comm 1417]
    exact Nat.mul_le_mul_left _ (upper i).le
  have hd := M.dF n
  rw [C_add'] at hd
  have hw := C_mono' F (u := fun i => 500 * D (Z B) i)
    (v := fun i => 1417 * W F i) ht n
  rw [C_smul, C_smul] at hw
  have hr := C_mono' F M.boundR n
  linarith only [hd, hw, hr, weighted F n]

theorem growth_square_scaled (M : Model F B P Q R) (mark : ∀ i, X F i ≤ H F P i)
    (upper : ∀ i, 500 * B i < 1417 * F i) (n) :
    500 * ((n+1) * C F F (n+1)) ≤ (2834 * (n+2) + 1000) * C F F n := by
  change 500 * D (C F F) n ≤ _
  linarith only [product_bound M mark n, D_square F n, derivative_scaled M upper n]

/-- From forest size 90 on, a uniform ratio strictly larger than 2.02. -/
theorem large90 (M : Model F B P Q R) (extra : ExtraPairs F B)
    (mark : ∀ i, X F i ≤ H F P i) (upper : ∀ i, 500 * B i < 1417 * F i)
    (j : ℕ) (hj : 90 ≤ j) : 101 * F j < 50 * B j := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n+3 := ⟨j-3, by omega⟩
  have h := derivative_lower_F M extra n
  have hs := D_square F n
  have ha := A_five M mark (fun i => by have := upper i; omega) (n+2)
  have hg := growth_square_scaled M mark upper (n+1)
  have hf := derivative_scaled M upper (n+2)
  have hp : 0 < C F F (n+1) := by
    rw [split_left F F M.f0]
    have := upper (n+1)
    omega
  have hn : (251000 + 1417*(n+4)) * (2834*(n+3)+1000) <
      25000 * (n+1) * (500 * (n+2)) := by
    have h87 : 87 ≤ n := by omega
    nlinarith only [h87, Nat.mul_le_mul_right n h87]
  have hl := Nat.mul_lt_mul_of_pos_right hn hp
  have hlt : (251000 + 1417*(n+4)) * C F F (n+2) < 25000 * (n+1) * C F F (n+1) := by
    refine Nat.lt_of_mul_lt_mul_left (a := 500 * (n+2)) ?_
    linarith only [Nat.mul_le_mul_left (251000 + 1417*(n+4)) hg, hl]
  unfold D at h hs hf
  have hb : (n+3) * (101 * F (n+3)) < (n+3) * (50 * B (n+3)) := by
    linarith only [h, hs, ha, hlt, hf]
  exact Nat.lt_of_mul_lt_mul_left hb

end KPLower
