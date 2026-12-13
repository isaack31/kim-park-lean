import KPWide
import Conjectures.KPStable

/-! Connect the packed finite certificates to the actual quotient cardinalities. -/
namespace KPWide
open KimPark KimPark.Sharp
open KPFinite (msetTerm groupTerm checks_spec evalSum)
open KPLower (Seq)

/-- Newton's identities for groups (including the empty forest)
and the logarithmic derivative for multisets of trees. -/
structure Prefix (m : ℕ) (F : Seq) (B : ℕ → Seq) : Prop where
  start : F 0 = 1
  empty : ∀ n, B 0 n = if n = 0 then 1 else 0
  forest : ∀ n, n ≤ N → n * F n = msetTerm (fun i => B m (i-1)) F n
  group : ∀ j n, 1 ≤ j → j ≤ m → n ≤ N → j * B j n = groupTerm F B j n

structure Unlimited (F B : Seq) : Prop where
  start : F 0 = 1
  empty : B 0 = 1
  forest : ∀ n, n ≤ N → n * F n = msetTerm (fun i => B (i-1)) F n
  groups : ∀ n, n ≤ N → n * B n = msetTerm F B n

private lemma sum_eq {f g : Seq} (n : ℕ) (h : ∀ i, 1 ≤ i → i ≤ n → f i = g i) :
    evalSum f n = evalSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evalSum, evalSum, ih (fun i hi hi' => h i hi (by omega)), h (n+1) (by omega) le_rfl]

private theorem mset_eq {v w v' w' : Seq} {n : ℕ}
    (hw : ∀ i, 1 ≤ i → i ≤ n → w i = w' i)
    (hv : ∀ i, i < n → v i = v' i) :
    msetTerm w v n = msetTerm w' v' n := by
  apply sum_eq
  intro i hi hin
  apply sum_eq
  intro k hk _
  have : 0 < i*k := Nat.mul_pos hi hk
  rw [hw i hi hin, hv _ (by omega)]

theorem Prefix.unique {m : ℕ} {F G : Seq} {B C : ℕ → Seq}
    (h : Prefix m F B) (g : Prefix m G C) (n : ℕ) (hn : n ≤ N) :
    F n = G n ∧ ∀ j, j ≤ m → B j n = C j n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have fg : F n = G n := by
      by_cases z : n = 0
      · rw [z, h.start, g.start]
      apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
      rw [h.forest n hn, g.forest n hn]
      apply mset_eq
      · intro i hi hin
        exact (ih (i-1) (by omega) (by omega)).2 m le_rfl
      · exact fun i hi => (ih i hi (by omega)).1
    have same (i) (hi : i ≤ n) : F i = G i := by
      rcases hi.eq_or_lt with rfl | lt
      · exact fg
      · exact (ih i lt (by omega)).1
    refine ⟨fg,?_⟩
    intro j
    induction j using Nat.strong_induction_on with
    | h j prev =>
      intro hj
      by_cases z : j = 0
      · rw [z, h.empty, g.empty]
      apply Nat.eq_of_mul_eq_mul_left (show 0 < j by omega)
      rw [h.group j n (by omega) hj hn, g.group j n (by omega) hj hn]
      apply sum_eq
      intro k hk _
      rw [same 0 (by omega), prev (j-k) (by omega) (by omega)]
      congr 1
      apply sum_eq
      intro i hi hik
      have prod := Nat.mul_pos hi hk
      have hin := hik.trans (Nat.div_le_self n k)
      rw [same i (hik.trans (Nat.div_le_self _ _)),
          (ih (n-i*k) (by omega) (by omega)).2 (j-k) (by omega)]

theorem Unlimited.unique {F G B C : Seq}
    (h : Unlimited F B) (g : Unlimited G C) (n : ℕ) (hn : n ≤ N) :
    F n = G n ∧ B n = C n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · simp [z, h.start, g.start, h.empty, g.empty]
    have pos : 0 < n := by omega
    have fg : F n = G n := by
      apply Nat.eq_of_mul_eq_mul_left pos
      rw [h.forest n hn, g.forest n hn]
      apply mset_eq
      · intro i hi hin
        exact (ih (i-1) (by omega) (by omega)).2
      · exact fun i hi => (ih i hi (by omega)).1
    refine ⟨fg, Nat.eq_of_mul_eq_mul_left pos ?_⟩
    rw [h.groups n hn, g.groups n hn]
    apply mset_eq
    · intro i _ hi
      rcases hi.eq_or_lt with rfl | lt
      · exact fg
      · exact (ih i lt (by omega)).1
    · exact fun i hi => (ih i hi (by omega)).2

theorem certified {m f : ℕ} {b : ℕ → ℕ} (h : FiniteRows m f b)
    (lo : 1 ≤ m) (hi : m ≤ 11) :
    Prefix m (coeff f) (fun j => coeff (b j)) := by
  refine ⟨small_zero h.1, ?_, fun _ hn => h.forest lo hn,
    fun _ _ hj hm hn => h.group hi hj hm hn⟩
  intro n
  rw [h.2.2.1]
  cases n with
  | zero => decide +kernel
  | succ n =>
    have lt : 1 < Decode.X ^ (n+1) :=
      one_lt_pow₀ (by decide +kernel : 1 < Decode.X) (by omega)
    rw [Decode.coeff_eq, Nat.div_eq_of_lt lt]
    simp

theorem actual (m : ℕ) : Prefix m (F m) (B m) := by
  refine ⟨(canonical m).f0,(canonical m).emptyB,?_,fun j n _ _ _ => (canonical m).groupB j n⟩
  intro n _
  unfold F B
  rw [Species.weightF]
  apply Decode.sum_eq
  intro i hi _
  cases i with
  | zero => omega
  | succ i => rfl

theorem actualInf : Unlimited forest groups :=
  ⟨(canonical 0).f0,(canonical 0).b0 0, fun n _ => forest_eq n, fun n _ => groups_eq n⟩

theorem decodeInf {f b : ℕ} (h : UnrestrictedRows f b) (n : ℕ) (hn : n ≤ N) :
    forest n = coeff f n ∧ groups n = coeff b n :=
  actualInf.unique ⟨small_zero h.1, small_zero h.2.2.1, fun _ hi => h.forest hi,
    fun _ hi => h.groups hi⟩ n hn

theorem below_spec {f b : ℕ} (hf : small f = true) (hb : small b = true)
    (test : below f b = true) (n : ℕ) (hn : n ≤ N) :
    1000 * coeff b n < 2321 * coeff f n := by
  by_cases hz : n = 0
  · rw [hz, small_zero hf, small_zero hb]; decide
  exact of_decide_eq_true (checks_spec test n (by omega) hn)

theorem low {m f : ℕ} {b : ℕ → ℕ} (h : FiniteRows m f b)
    (lo : 1 ≤ m) (hi : m ≤ 11) (test : below f (b m) = true) (n : ℕ) (hn : n ≤ N) :
    1000 * B m m n < 2321 * F m n := by
  obtain ⟨a,c⟩ := (actual m).unique (certified h lo hi) n hn
  rw [a,c m le_rfl]
  exact below_spec h.1 (h.small_group le_rfl) test n hn

theorem high {f b u : ℕ} {g : ℕ → ℕ} (hinf : UnrestrictedRows f b)
    (h : FiniteRows 11 u g) (test : below u b = true)
    (m n : ℕ) (hm : 11 ≤ m) (hn : n ≤ N) :
    1000 * B m m n < 2321 * F m n := by
  have large := (mono (Nat.le_max_left m n) n).2
  rw [(diagonal _ n (Nat.le_max_right m n)).2,(decodeInf hinf n hn).2] at large
  have smallF := (mono hm n).1
  rw [((actual 11).unique (certified h (by decide) le_rfl) n hn).1] at smallF
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 1000 large)
    (lt_of_lt_of_le (below_spec h.1 hinf.2.2.1 test n hn) (Nat.mul_le_mul_left 2321 smallF))

end KPWide
