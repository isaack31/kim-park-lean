import Conjectures.KPUpper
import Conjectures.KPLower
import Conjectures.KPFinite

/-!
One parametric statement of Kim–Park's Conjecture 4.2.
The hypotheses describe the counting model and the identification of the
certified coefficient blocks. No numerical inequality for the prefix is
assumed. KPRecurrences derives Prefix from the counting recurrences.
KPModels derives the counting hypotheses for the recursive species.
KPComplete transfers the inequalities to the local recolouring quotients.
-/

namespace KimPark
open KPLower

/-- View the counting series over the rationals for the exponential bound. -/
def rat (u : Seq) : KPUpper.Seq := fun i => u i

theorem cast_conv (u v : Seq) (n : ℕ) :
    KPUpper.conv (rat u) (rat v) n = rat (C u v) n := by
  simp [KPUpper.conv, rat, C, Nat.cast_sum]

theorem cast_deriv (u : Seq) : KPUpper.deriv (rat u) = rat (D u) := by
  funext n
  simp [KPUpper.deriv, rat, D]

theorem cast_x (u : Seq) : KPUpper.x (rat u) = rat (X u) := by
  funext n
  cases n <;> simp [KPUpper.x, rat, X, Z, tail]

/-- Extra combinatorial facts used for the upper bound. The inherited
model contains both derivative equations and the cycle-correction bounds.
Here B counts at most m groups, P at most m−1 groups, and Z B counts trees. -/
structure Counting (F B P Q R : Seq) : Prop extends Model F B P Q R where
  boundQX : ∀ i, Q i ≤ C (X F) B i
  room : ExtraPairs F B
  f1 : F 1 = 1
  f2 : F 2 = 2
  f3 : F 3 = 5
  forestGrowth : ∀ i, 2 * F (i+3) + 2 * F (i+2) ≤ F (i+4)
  marking : ∀ i, X F i + (if 3 ≤ i then F (i-2) else 0) ≤ Z (C F P) i
  allGroups : ∀ i, rat P i ≤ KPUpper.expSeq (KPUpper.V (rat F)) i

variable {F B P Q R : Seq}

/-- The same H and A serve both bounds. -/
theorem balance (M : Counting F B P Q R) (n : ℕ) :
    KPUpper.conv (rat (Z (C F P))) (KPUpper.deriv (rat F)) n +
      rat (A F B Q R) n = KPUpper.deriv (rat F) n := by
  rw [cast_deriv, cast_conv, ← funext (C_Z' F P)]
  unfold rat
  exact_mod_cast (derivative_balance M.toModel n).symm

theorem group_deriv (M : Counting F B P Q R) (n : ℕ) :
    KPUpper.deriv (rat B) n =
      KPUpper.conv (rat P) (KPUpper.deriv (rat F)) n + rat Q n := by
  rw [cast_deriv, cast_deriv, cast_conv]
  unfold rat
  exact_mod_cast M.dB n

theorem correction (M : Counting F B P Q R) (n : ℕ) :
    rat Q n ≤ rat (A F B Q R) n := by
  have hh : C F B n ≤ A F B Q R n := by
    unfold A
    exact C_mono' F (fun i => by omega) n
  unfold rat
  exact_mod_cast (M.boundQ n).trans hh

theorem mark_base (M : Counting F B P Q R) (n) : X F n ≤ H F P n := by
  unfold H
  rw [C_Z']
  exact (Nat.le_add_right _ _).trans (M.marking n)

/-- Twice FT is at most 2x+x² by the pair count. -/
theorem twice_FT (M : Counting F B P Q R) (n) :
    2 * C F (Z B) n ≤ 2 * X F n + C (X F) (X F) n := by
  rw [split_left F _ M.f0]
  have := M.treePairs n
  have := mixed (tree_le_X M.toModel) n
  omega

/-- Since H ≤ FT and x F′ ≤ F′, we have 2H F′ ≤ 3x F′. -/
theorem compare_marked (M : Counting F B P Q R) (n : ℕ) :
    2 * KPUpper.conv (rat (Z (C F P))) (KPUpper.deriv (rat F)) n ≤
      3 * KPUpper.conv (KPUpper.x (rat F)) (KPUpper.deriv (rat F)) n := by
  rw [cast_x, cast_deriv, cast_conv, cast_conv, ← funext (C_Z' F P)]
  have h : ∀ i, 2 * H F P i ≤ 2 * X F i + C (X F) (X F) i :=
    fun i => (Nat.mul_le_mul_left 2 (H_le M.toModel i)).trans (twice_FT M i)
  have he := C_mono' (D F) h n
  rw [C_smul, C_add', C_smul, comm (D F) (H F P), comm (D F) (X F),
      comm (D F) (C (X F) (X F)), assoc] at he
  have hx : ∀ i, C (X F) (D F) i ≤ D F i := by
    intro i
    have := C_mono (mark_base M) (D F) i
    have := derivative_balance M.toModel i
    omega
  have ht := C_mono' (X F) hx n
  unfold rat
  exact_mod_cast (show 2 * C (H F P) (D F) n ≤ 3 * C (X F) (D F) n by omega)

theorem correction_shift (M : Counting F B P Q R) (n : ℕ) :
    rat (A F B Q R) n + rat Q (n+2) ≤ rat (A F B Q R) (n+2) := by
  have hb : ∀ i, F i ≤ B i := by
    intro i
    have := M.incl i
    have := M.forestPairs i
    have := congrFun (decompose F M.f0) i
    omega
  have hfb : C F B n ≤ B (n+2) := by
    have h := twice_FT M (n+1)
    rw [C_Z', Z] at h
    have := M.forestPairs (n+1)
    have := M.incl (n+1)
    have := tree_le M.toModel (n+2)
    rw [Z] at this
    have := hb (n+2)
    omega
  have hs : ∀ i, Z (Z F) i ≤ F i := by
    intro i
    match i with
    | 0 | 1 => simp [Z]
    | 2 => simp [Z, M.f0, M.f2]
    | 3 => simp [Z, M.f1, M.f3]
    | i+4 =>
      change F (i+2) ≤ F (i+4)
      have := M.forestGrowth i
      omega
  have shift (U : Seq) : C F U n ≤ C F U (n+2) := by
    have h := C_mono hs U (n+2)
    simpa only [C_Z, Z] using h
  have b := split_left F B M.f0 (n+2)
  have q := M.boundQX (n+2)
  have hn : A F B Q R n + Q (n+2) ≤ A F B Q R (n+2) := by
    unfold A
    simp only [C_add']
    have := shift (Z Q)
    have := shift R
    omega
  unfold rat
  exact_mod_cast hn

theorem upper_scaled (M : Counting F B P Q R) (j : ℕ) : 500 * B j < 1417 * F j := by
  have f0 : rat F 0 = 1 := by simp [rat, M.f0]
  have f1 : rat F 1 = 1 := by simp [rat, M.f1]
  have f2 : rat F 2 = 2 := by simp [rat, M.f2]
  have f3 : rat F 3 = 5 := by simp [rat, M.f3]
  have hg (i : ℕ) : 2 * rat F (i+3) + 2 * rat F (i+2) ≤ rat F (i+4) := by
    unfold rat
    exact_mod_cast M.forestGrowth i
  have hm (i : ℕ) : KPUpper.x (rat F) i + (if 3 ≤ i then rat F (i-2) else 0)
      ≤ rat (Z (C F P)) i := by
    rw [cast_x]
    unfold rat
    exact_mod_cast M.marking i
  obtain ⟨hf, hd⟩ := KPUpper.growth (rat F) f0 f1 f2 f3 hg
  have hp (i : ℕ) : 0 < KPUpper.deriv (rat F) i :=
    mul_pos (by positivity) (hf (i+1))

  have hw := KPUpper.weighted _ _ _ _ _ _ hp
    (KPUpper.marked _ _ f1 f2 hf hd hm) (balance M)
    (KPUpper.shift_bound _ f1 f3 hf hd hg) (compare_marked M) (correction M) (correction_shift M)
  cases j with
  | zero => simp [M.f0, M.b0]
  | succ n =>
    have h := KPUpper.deriv_upper _ _ _ _ _ _ (KPUpper.V_nonneg _ hf)
      hp (fun i => Nat.cast_nonneg _) (fun _ => le_rfl) hw M.allGroups (group_deriv M) n
    unfold KPUpper.deriv at h
    rw [← mul_assoc, mul_comm (1417 / 500 : ℚ), mul_assoc] at h
    have hu : rat B (n+1) < 1417 / 500 * rat F (n+1) :=
      lt_of_mul_lt_mul_left h (by positivity)
    have hh : 500 * rat B (n+1) < 1417 * rat F (n+1) := by linarith
    unfold rat at hh
    exact_mod_cast hh

theorem upper (M : Counting F B P Q R) (j : ℕ) : B j < 3 * F j := by
  have := upper_scaled M j
  omega

/-- Three finite models suffice. From five colours on, compare trees
at capacity five with forests in the unrestricted model. -/
structure Prefix (f b : ℕ → Seq) (u : Seq) : Prop where
  f3 : ∀ j, j ≤ KPFinite.N → f 3 j = KPFinite.coeff KPFinite.f3 j
  b3 : ∀ j, j ≤ KPFinite.N → b 3 j = KPFinite.coeff (KPFinite.b3 3) j
  f4 : ∀ j, j ≤ KPFinite.N → f 4 j = KPFinite.coeff KPFinite.f4 j
  b4 : ∀ j, j ≤ KPFinite.N → b 4 j = KPFinite.coeff (KPFinite.b4 4) j
  b5 : ∀ j, j ≤ KPFinite.N → b 5 j = KPFinite.coeff (KPFinite.b5 5) j
  fInf : ∀ j, j ≤ KPFinite.N → u j = KPFinite.coeff KPFinite.fInf j

variable {f b p q r : ℕ → Seq} {u : Seq}

theorem finite_margin (rows : Prefix f b u)
    (domF : ∀ m, 5 ≤ m → ∀ j, j ≤ KPFinite.N → f m j ≤ u j)
    (domB : ∀ m, 5 ≤ m → ∀ j, b 5 j ≤ b m j)
    (m : ℕ) (hm : 3 ≤ m) (j : ℕ) (lo : 11 ≤ j) (hi : j ≤ KPFinite.N)
    (ne : ¬ (m = 3 ∧ j = 11)) : 101 * f m j < 50 * b m j := by
  obtain ⟨h3,h4,h5⟩ := KPFinite.finiteInequalities
  by_cases h : 5 ≤ m
  · have hh : 101 * u j < 50 * b 5 j := by
      rw [rows.fInf j hi, rows.b5 j hi]
      exact KPFinite.margin_spec h5 j lo hi
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (domF m h j hi))
      (hh.trans_le (Nat.mul_le_mul_left _ (domB m h j)))
  rcases show m = 3 ∨ m = 4 by omega with rfl | rfl
  · rw [rows.f3 j hi, rows.b3 j hi]
    exact KPFinite.margin_spec h3 j (by omega) hi
  · rw [rows.f4 j hi, rows.b4 j hi]
    exact KPFinite.margin_spec h4 j lo hi

theorem finite_base (rows : Prefix f b u)
    (domF : ∀ m, 5 ≤ m → ∀ j, j ≤ KPFinite.N → f m j ≤ u j)
    (domB : ∀ m, 5 ≤ m → ∀ j, b 5 j ≤ b m j)
    (m : ℕ) (hm : 3 ≤ m) (j : ℕ) (lo : 11 ≤ j) (hi : j ≤ 63) :
    2 * f m j < b m j := by
  by_cases e : m = 3 ∧ j = 11
  · obtain ⟨rfl,rfl⟩ := e
    rw [rows.f3 11 (by decide),rows.b3 11 (by decide),
        KPFinite.threshold.2.2.1,KPFinite.threshold.2.2.2]
    decide
  · have := finite_margin rows domF domB m hm j lo (hi.trans (by decide)) e
    omega

/-- Only indices up to 63 (trees of size at most 64) are used here. -/
theorem conjecture42
    (models : ∀ m, 3 ≤ m → Counting (f m) (b m) (p m) (q m) (r m))
    (rows : Prefix f b u)
    (domF : ∀ m, 5 ≤ m → ∀ j, j ≤ KPFinite.N → f m j ≤ u j)
    (domB : ∀ m, 5 ≤ m → ∀ j, b 5 j ≤ b m j)
    (m : ℕ) (hm : 3 ≤ m) :
    (∀ n, 12 ≤ n → 2 * f m (n-1) < Z (b m) n) ∧
    (∀ n, 1 ≤ n → Z (b m) n < 3 * f m (n-1)) := by
  have M := models m hm
  constructor
  · rintro (_|j) hn
    · omega
    exact lower M.toModel M.room (mark_base M) (upper M)
      (finite_base rows domF domB m hm) j (by omega)
  · rintro (_|j) hn
    · omega
    exact upper M j

/-- The threshold 12 cannot be uniformly decreased, already for m = 3. -/
theorem sharp (rows : Prefix f b u) :
    Z (b 3) 11 < 2 * f 3 10 ∧ 2 * f 3 11 < Z (b 3) 12 := by
  change b 3 10 < 2 * f 3 10 ∧ 2 * f 3 11 < b 3 11
  obtain ⟨hb10, hf10, hb11, hf11⟩ := KPFinite.threshold
  rw [rows.b3 10 (by decide), rows.f3 10 (by decide),
      rows.f3 11 (by decide), rows.b3 11 (by decide), hb10, hf10, hb11, hf11]
  decide

end KimPark
