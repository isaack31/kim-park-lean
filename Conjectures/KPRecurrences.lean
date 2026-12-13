import Conjectures.KimPark
import Conjectures.KPDecode

namespace KimPark
open KPFinite KPLower

/-- Newton's identities for groups (including the empty forest)
and the logarithmic derivative for multisets of trees. -/
structure Recurrences (m : ℕ) (F : Seq) (B : ℕ → Seq) (L : ℕ := N) : Prop where
  start : F 0 = 1
  empty : ∀ n, B 0 n = if n = 0 then 1 else 0
  forest : ∀ n, n ≤ L → n * F n = msetTerm (fun i => B m (i-1)) F n
  group : ∀ j n, 1 ≤ j → j ≤ m → n ≤ L → j * B j n = groupTerm F B j n

structure Unbounded (F B : Seq) (L : ℕ := N) : Prop where
  start : F 0 = 1
  empty : B 0 = 1
  forest : ∀ n, n ≤ L → n * F n = msetTerm (fun i => B (i-1)) F n
  groups : ∀ n, n ≤ L → n * B n = msetTerm F B n

private theorem mset_eq {v w v' w' : Seq} {n : ℕ}
    (hw : ∀ i, 1 ≤ i → i ≤ n → w i = w' i)
    (hv : ∀ i, i < n → v i = v' i) :
    msetTerm w v n = msetTerm w' v' n := by
  apply Decode.sum_eq
  intro i hi hin
  apply Decode.sum_eq
  intro k hk _
  have : 0 < i*k := Nat.mul_pos hi hk
  rw [hw i hi hin, hv _ (by omega)]

theorem Recurrences.unique {L : ℕ} {m : ℕ} {F G : Seq} {B C : ℕ → Seq}
    (h : Recurrences m F B L) (g : Recurrences m G C L) (n : ℕ) (hn : n ≤ L) :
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
      apply Decode.sum_eq
      intro k hk _
      rw [same 0 (by omega), prev (j-k) (by omega) (by omega)]
      congr 1
      apply Decode.sum_eq
      intro i hi hik
      have prod := Nat.mul_pos hi hk
      have hin := hik.trans (Nat.div_le_self n k)
      rw [same i hin,
          (ih (n-i*k) (by omega) (by omega)).2 (j-k) (by omega)]

theorem Unbounded.unique {L : ℕ} {F G B C : Seq}
    (h : Unbounded F B L) (g : Unbounded G C L) (n : ℕ) (hn : n ≤ L) :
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

theorem certified {cfg : Window} {m f : ℕ} {b : ℕ → ℕ} (h : cfg.FiniteRows m f b)
    (lo : 1 ≤ m) (hi : m ≤ cfg.N) :
    Recurrences m (cfg.coeff f) (fun j => cfg.coeff (b j)) cfg.N := by
  refine ⟨small_zero h.1, ?_, fun _ hn => h.forest lo hn,
    fun _ _ hj hm hn => h.group hi hj hm hn⟩
  intro n
  rw [h.2.2.1]
  cases n with
  | zero => cases cfg <;> decide +kernel
  | succ n =>
    have lt : 1 < (Decode.X cfg) ^ (n+1) :=
      one_lt_pow₀ (by cases cfg <;> decide +kernel : 1 < (Decode.X cfg)) (by omega)
    rw [Decode.coeff_eq, Nat.div_eq_of_lt lt]
    simp

theorem certified_unbounded {cfg : Window} {f b : ℕ} (h : cfg.UnrestrictedRows f b) :
    Unbounded (cfg.coeff f) (cfg.coeff b) cfg.N :=
  ⟨small_zero h.1, small_zero h.2.2.1, fun _ hi => h.forest hi, fun _ hi => h.groups hi⟩

theorem certifiedInf : Unbounded (coeff fInf) (coeff bInf) := certified_unbounded rowsInf

variable {f q r : ℕ → Seq} {B : ℕ → ℕ → Seq} {u v : Seq}

/-- The recurrence equations alone determine all the data used
in the finite checks. No coefficient values are supplied by the caller. -/
theorem prefix_of_recurrences
    (recurs : ∀ m, 3 ≤ m → m ≤ 5 → Recurrences m (f m) (B m))
    (inf : Unbounded u v) : Prefix f (fun m => B m m) u := by
  have t3 := (recurs 3 (by decide) (by decide)).unique (certified rows3 (by decide) (by decide))
  have t4 := (recurs 4 (by decide) (by decide)).unique (certified rows4 (by decide) (by decide))
  have t5 := (recurs 5 (by decide) (by decide)).unique (certified rows5 (by decide) (by decide))
  exact ⟨fun n hn => (t3 n hn).1, fun n hn => (t3 n hn).2 3 le_rfl,
    fun n hn => (t4 n hn).1, fun n hn => (t4 n hn).2 4 le_rfl,
    fun n hn => (t5 n hn).2 5 le_rfl,
    fun n hn => (inf.unique certifiedInf n hn).1⟩

/-- Conditional on the counting identities, estimates and inclusions
for coloured forests. Index m selects the model, j the group capacity. -/
theorem bounds
    (models : ∀ m, 3 ≤ m → Counting (f m) (B m m) (B m (m-1)) (q m) (r m))
    (recurs : ∀ m, 3 ≤ m → m ≤ 5 → Recurrences m (f m) (B m))
    (inf : Unbounded u v)
    (domF : ∀ m, 5 ≤ m → ∀ j, j ≤ N → f m j ≤ u j)
    (domB : ∀ m, 5 ≤ m → ∀ j, B 5 5 j ≤ B m m j)
    (m : ℕ) (hm : 3 ≤ m) :
    (∀ n, 12 ≤ n → 2 * f m (n-1) < Z (B m m) n) ∧
    (∀ n, 1 ≤ n → Z (B m m) n < 3 * f m (n-1)) :=
  conjecture42 (p := fun k => B k (k-1)) models
    (prefix_of_recurrences recurs inf) domF domB m hm

theorem sharp_three {F : Seq} {G : ℕ → Seq} (recurs : Recurrences 3 F G) :
    Z (G 3) 11 < 2 * F 10 ∧ 2 * F 11 < Z (G 3) 12 := by
  have h := recurs.unique (certified rows3 (by decide) (by decide))
  obtain ⟨hb10, hf10, hb11, hf11⟩ := KPFinite.threshold
  unfold coeff at hb10 hf10 hb11 hf11
  change G 3 10 < 2 * F 10 ∧ 2 * F 11 < G 3 11
  rw [(h 10 (by decide)).1, (h 11 (by decide)).1, (h 10 (by decide)).2 3 le_rfl,
      (h 11 (by decide)).2 3 le_rfl, hb10, hf10, hb11, hf11]
  decide

end KimPark
