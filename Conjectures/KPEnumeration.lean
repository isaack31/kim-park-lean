import Conjectures.KPGrades
import Conjectures.KPCounts
import Conjectures.KPPowers

/-! Derive the group and forest recurrences from finite sets of objects. -/
noncomputable section
namespace KimPark
open KPMark KPLower KPFinite Finset
open scoped Classical

private lemma empty_grade {α : Type} (w : α → ℕ)
    (H : ∀ n, ∃ U : Finset α, ∀ x, w x ≤ n → x ∈ U) (n : ℕ) :
    (fixed w H 0 n).card = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    have : fixed w H 0 0 = {0} := by
      ext s
      simp only [mem_fixed, Multiset.card_eq_zero, mem_singleton]
      exact ⟨And.left,fun h => ⟨h,by simp [h]⟩⟩
    simp [this]
  | succ n =>
    have : fixed w H 0 (n+1) = ∅ := by
      ext s
      simp only [mem_fixed, Multiset.card_eq_zero, notMem_empty, iff_false]
      rintro ⟨rfl,h⟩
      simp at h
    simp [this]

namespace Species
variable {m : ℕ} (S : Species m)

private theorem all_empty (g : S.Groups) (hz : wt (wt S.w) g = 0) :
    g = Multiset.replicate g.card 0 := by
  induction g using Multiset.induction_on with
  | empty => simp
  | cons s g ih =>
    rw [wt_cons] at hz
    have e : s = 0 := Multiset.card_eq_zero.mp (by have := length_bound S.pos s; omega)
    rw [Multiset.card_cons, Multiset.replicate_succ, e]
    exact (Multiset.cons_inj_right _).mpr (ih (by omega))

theorem b0 (j : ℕ) : S.B j 0 = 1 := by
  have hh : wt (wt S.w) (Multiset.replicate j 0) = 0 := by
    induction j with
    | zero => simp
    | succ j ih => simp [Multiset.replicate_succ, ih]
  have : S.groups j 0 = {Multiset.replicate j 0} := by
    ext g
    rw [mem_fixed, mem_singleton]
    exact ⟨fun h => (S.all_empty g h.2).trans (by rw [h.1]),
      fun e => e.symm ▸ ⟨Multiset.card_replicate .., hh⟩⟩
  simp [B, this]

theorem weightF (n : ℕ) : n * S.F n = msetTerm (Z (S.B m)) S.F n := by
  rw [← S.tree]
  exact count_msets S.w S.trees S.forests S.mem_trees S.mem_forests S.pos n

theorem weightB (j n : ℕ) : n * S.B j n =
    evalSum (fun i => evalSum (fun k => i * S.F i * S.B (j-k) (n-i*k)) (min j (n/i))) n :=
  count_weight_groups (wt S.w) S.forests S.groups S.mem_forests (mem_fixed _ _) j n

theorem groupB (j n : ℕ) : j * S.B j n = groupTerm S.F S.B j n :=
  count_groups (wt S.w) S.forests S.groups S.mem_forests (mem_fixed _ _) j n

theorem groupL (j n : ℕ) : j * S.L j n = groupTerm S.T S.L j n :=
  count_groups S.w S.trees S.parts S.mem_trees (mem_fixed _ _) j n

theorem emptyB (n : ℕ) : S.B 0 n = if n = 0 then 1 else 0 :=
  empty_grade (wt S.w) S.forests_bounded n

theorem emptyL (n : ℕ) : S.L 0 n = if n = 0 then 1 else 0 :=
  empty_grade S.w S.bounded n

theorem recurs {L : ℕ} : Recurrences m S.F S.B L := by
  refine ⟨S.f0,S.emptyB,?_,fun j n _ _ _ => S.groupB j n⟩
  intro n _
  rw [S.weightF]
  apply Decode.sum_eq
  intro i hi _
  cases i with
  | zero => omega
  | succ i => rfl

theorem triples (hm : 3 ≤ m) (i : ℕ) : C S.F (C S.F S.F) i ≤ 6 * S.B m i :=
  (group_three S.F S.B S.emptyB S.groupB i).trans (Nat.mul_le_mul_left _ (S.mono 3 m hm i))

theorem forestPairs (hm : 3 ≤ m) (i : ℕ) :
    2 * E i + 2 * X S.F i + C (X S.F) (X S.F) i + diag (X S.F) i ≤ 2 * S.B (m-1) i := by
  have h := group_two S.F S.B S.emptyB S.groupB i
  have b := S.mono 2 (m-1) (by omega) i
  have he : S.F i = E i + X S.F i := congrFun (decompose S.F S.f0) i
  have hd : diag S.F i = E i + diag (X S.F) i := by
    cases i with
    | zero => simp [KPLower.diag, E, X, Z, S.f0]
    | succ i =>
      simp only [KPLower.diag, E, zero_add]
      split
      · obtain ⟨j,hj⟩ : ∃ j, (i+1)/2 = j+1 := ⟨(i+1)/2-1, by omega⟩
        rw [hj]; rfl
      · rfl
  rw [split_left S.F S.F S.f0, comm (X S.F) S.F, split_left S.F (X S.F) S.f0] at h
  omega

theorem treePairs (i : ℕ) :
    2 * Z (S.B m) i + C (Z (S.B m)) (Z (S.B m)) i + diag (Z (S.B m)) i ≤ 2 * X S.F i := by
  rw [← S.tree, add_assoc, ← group_two S.T S.L S.emptyL S.groupL, ← group_one S.T S.L S.emptyL S.groupL i]
  cases i with
  | zero =>
    have hh (j : ℕ) (hj : 0 < j) : S.L j 0 = 0 := by
      unfold L
      rw [card_eq_zero]
      ext s
      simp only [mem_fixed, notMem_empty, iff_false]
      have := length_bound S.pos s
      omega
    simp [hh 1 (by decide), hh 2 (by decide), X, Z]
  | succ i =>
    have h : S.parts 1 (i+1) ∪ S.parts 2 (i+1) ⊆ S.forests (i+1) := by
      intro s hs
      simp only [parts, mem_union, mem_fixed, mem_forests] at *
      exact hs.elim And.right And.right
    have hd : Disjoint (S.parts 1 (i+1)) (S.parts 2 (i+1)) := by
      simp only [Finset.disjoint_left, parts, mem_fixed]
      rintro s ⟨h,_⟩ ⟨k,_⟩
      omega
    have le := card_le_card h
    rw [card_union_of_disjoint hd] at le
    change S.L 1 (i+1) + S.L 2 (i+1) ≤ S.F (i+1) at le
    rw [X, Z, tail]; omega

theorem T_le_F (i : ℕ) : Z (S.B m) i ≤ S.F i := by
  have := S.treePairs i
  have h := congrFun (decompose S.F S.f0) i
  omega

end Species
end KimPark

noncomputable section
namespace KimPark.Species
open KPMark KPLower KPFinite Finset
open scoped Classical
variable {m : ℕ} (S : Species m)

/-- The singleton and pair classes leave room for every nonempty forest
with two additional isolated vertices. -/
theorem extraPairs (leaf : ∃ a : S.Tree, S.w a = 1) : ExtraPairs S.F (S.B m) := by
  intro i
  match i with
  | 0 => exact S.treePairs 0
  | 1 => exact S.treePairs 1
  | 2 => exact S.treePairs 2
  | n+3 =>
    obtain ⟨a, ha⟩ := leaf
    let extra := (S.forests (n+1)).image (fun u => a ::ₘ a ::ₘ u)
    have size : extra.card = S.F (n+1) :=
      card_image_of_injective _ (fun _ _ h =>
        (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h))
    have h : S.parts 1 (n+3) ∪ S.parts 2 (n+3) ∪ extra ⊆ S.forests (n+3) := by
      intro s hs
      rcases mem_union.mp hs with hu | he
      · simp only [parts, mem_union, mem_fixed, mem_forests] at hu ⊢
        exact hu.elim And.right And.right
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp he
        rw [mem_forests, wt_cons, wt_cons, (S.mem_forests ..).mp hu, ha]
        omega
    have hd : Disjoint (S.parts 1 (n+3)) (S.parts 2 (n+3)) := by
      simp only [Finset.disjoint_left, parts, mem_fixed]
      rintro s ⟨h,_⟩ ⟨k,_⟩
      omega
    have he : Disjoint (S.parts 1 (n+3) ∪ S.parts 2 (n+3)) extra := by
      apply disjoint_left.mpr
      intro s hs h'
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h'
      have hn : u ≠ 0 := by
        intro hz
        rw [hz, mem_forests, wt_zero] at hu
        omega
      have hc : u.card ≠ 0 := fun h => hn (Multiset.card_eq_zero.mp h)
      simp only [parts, mem_union, mem_fixed, Multiset.card_cons] at hs
      omega
    have le := card_le_card h
    rw [card_union_of_disjoint he, card_union_of_disjoint hd, size] at le
    change S.L 1 (n+3) + S.L 2 (n+3) + S.F (n+1) ≤ S.F (n+3) at le
    rw [← S.tree, add_assoc (2 * S.T _) (C _ _ _), ← group_two S.T S.L S.emptyL S.groupL,
      ← group_one S.T S.L S.emptyL S.groupL (n+3)]
    simpa only [mul_add] using Nat.mul_le_mul_left 2 le

end KimPark.Species
end
