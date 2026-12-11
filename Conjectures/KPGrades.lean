import Conjectures.KPRealize
import Conjectures.KPMark
import Conjectures.KPRecurrences
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod

/-! Finite grades of the two nested multiset constructions. -/
noncomputable section
namespace KimPark
open KPMark KPLower Finset
open scoped Classical
variable {α : Type}

def lists (U : Finset α) : ℕ → Finset (Multiset α)
  | 0 => {0}
  | n+1 => insert 0 (U.biUnion fun a => (lists U n).image (Multiset.cons a))

lemma lists_mem {U : Finset α} {s : Multiset α} {n : ℕ} (hc : s.card ≤ n)
    (hu : ∀ a ∈ s, a ∈ U) : s ∈ lists U n := by
  induction n generalizing s with
  | zero =>
    have : s = 0 := Multiset.card_eq_zero.mp (by omega)
    simp [this, lists]
  | succ n ih =>
    induction s using Multiset.induction_on with
    | empty => simp [lists]
    | cons a t _ =>
      rw [Multiset.card_cons] at hc
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨a, hu a (by simp),
        mem_image.mpr ⟨t, ih (by omega) (fun b hb => hu b (by simp [hb])), rfl⟩⟩)

lemma length_bound {w : α → ℕ} (hw : ∀ x, 0 < w x) (s : Multiset α) :
    s.card ≤ wt w s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => rw [Multiset.card_cons, wt_cons]; have := hw a; omega

lemma finite_grade (w : α → ℕ) (H : ∀ n, ∃ U : Finset α, ∀ x, w x ≤ n → x ∈ U) (n : ℕ) :
    ∃ U : Finset α, ∀ x, x ∈ U ↔ w x = n := by
  obtain ⟨U,h⟩ := H n
  exact ⟨U.filter (fun x => w x = n), fun x =>
    mem_filter.trans ⟨And.right, fun e => ⟨h x e.le,e⟩⟩⟩

namespace Species
variable {m : ℕ} (S : Species m)

abbrev Forest := Multiset S.Tree
abbrev Groups := Multiset S.Forest

theorem pos (x : S.Tree) : 0 < S.w x := by rw [S.rw]; omega

theorem bounded (n : ℕ) : ∃ U : Finset S.Tree, ∀ x, S.w x ≤ n → x ∈ U := by
  induction n with
  | zero => exact ⟨∅, fun x hx => False.elim (not_le_of_gt (S.pos x) hx)⟩
  | succ n ih =>
    obtain ⟨U,h⟩ := ih
    refine ⟨(lists (lists U n) m).preimage S.root S.inj.injOn, ?_⟩
    intro x hx
    rw [mem_preimage]
    have hr : wt (wt S.w) (S.root x) ≤ n := Nat.le_of_succ_le_succ ((S.rw x).symm.le.trans hx)
    apply lists_mem (S.rc x).le
    intro s hs
    have hh := (le_wt (wt S.w) hs).trans hr
    exact lists_mem ((length_bound S.pos s).trans hh)
      (fun a ha => h a ((le_wt S.w ha).trans hh))

theorem forests_bounded (n : ℕ) : ∃ U : Finset S.Forest, ∀ x, wt S.w x ≤ n → x ∈ U := by
  obtain ⟨U,h⟩ := S.bounded n
  exact ⟨lists U n, fun s hs => lists_mem ((length_bound S.pos s).trans hs)
    (fun a ha => h a ((le_wt S.w ha).trans hs))⟩

def trees (n : ℕ) : Finset S.Tree := (finite_grade S.w S.bounded n).choose
def forests (n : ℕ) : Finset S.Forest := (finite_grade (wt S.w) S.forests_bounded n).choose

@[simp] theorem mem_trees (n : ℕ) (x : S.Tree) : x ∈ S.trees n ↔ S.w x = n :=
  (finite_grade S.w S.bounded n).choose_spec x

@[simp] theorem mem_forests (n : ℕ) (x : S.Forest) : x ∈ S.forests n ↔ wt S.w x = n :=
  (finite_grade (wt S.w) S.forests_bounded n).choose_spec x

end Species

def fixed (w : α → ℕ) (H : ∀ n, ∃ U : Finset α, ∀ x, w x ≤ n → x ∈ U)
    (j n : ℕ) : Finset (Multiset α) :=
  (lists (H n).choose j).filter (fun g => g.card = j ∧ wt w g = n)

@[simp] theorem mem_fixed (w : α → ℕ) (H : ∀ n, ∃ U : Finset α, ∀ x, w x ≤ n → x ∈ U)
    (j n : ℕ) (g : Multiset α) : g ∈ fixed w H j n ↔ g.card = j ∧ wt w g = n := by
  rw [fixed, mem_filter]
  exact ⟨And.right, fun h => ⟨lists_mem h.1.le
    (fun a ha => (H n).choose_spec a ((le_wt w ha).trans h.2.le)),h⟩⟩

namespace Species
variable {m : ℕ} (S : Species m)
abbrev groups := fixed (wt S.w) S.forests_bounded
abbrev parts := fixed S.w S.bounded

def F (n : ℕ) := (S.forests n).card
def T (n : ℕ) := (S.trees n).card
def B (j n : ℕ) := (S.groups j n).card
def L (j n : ℕ) := (S.parts j n).card

theorem tree : S.T = Z (S.B m) := by
  funext n
  cases n with
  | zero =>
    have : S.trees 0 = ∅ := by
      ext a
      simp [(S.pos a).ne']
    simp [T, this, Z]
  | succ n =>
    change (S.trees (n+1)).card = (S.groups m n).card
    refine card_bij (fun a _ => S.root a) ?_ (fun _ _ _ _ h => S.inj h) ?_
    · intro a ha
      rw [mem_trees, S.rw] at ha
      exact (mem_fixed ..).mpr ⟨S.rc a,Nat.succ.inj ha⟩
    · intro g hg
      obtain ⟨hc,hw⟩ := (mem_fixed ..).mp hg
      obtain ⟨a,rfl⟩ := S.onto g hc
      exact ⟨a,(S.mem_trees ..).mpr ((S.rw a).trans (congrArg Nat.succ hw)),rfl⟩

theorem f0 : S.F 0 = 1 := by
  have : S.forests 0 = {0} := by
    ext a
    rw [mem_forests, mem_singleton]
    exact ⟨fun h => Multiset.card_eq_zero.mp ((length_bound S.pos a).trans h.le |>.antisymm
      (Nat.zero_le _)),fun h => by simp [h]⟩
  simp [F, this]

theorem mono (j k : ℕ) (h : j ≤ k) (n : ℕ) : S.B j n ≤ S.B k n := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    apply ih.trans
    exact card_le_card_of_injOn (Multiset.cons 0)
      (fun g hg => by simpa [groups] using (show g ∈ S.groups k n from hg))
      (fun _ _ _ _ e => (Multiset.cons_inj_right _).mp e)

end Species
end KimPark
