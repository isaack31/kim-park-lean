import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A concrete realization of the recursive multiset model of Kim--Park.
The raw storage is a finite list tree. Only trees built by packing unordered
groups are admitted, so the list representatives introduce no extra classes. -/
namespace KimPark

structure Species (m : ℕ) where
  Tree : Type
  w : Tree → ℕ
  root : Tree → Multiset (Multiset Tree)
  inj : Function.Injective root
  rc : ∀ a, (root a).card = m
  rw : ∀ a, w a = ((root a).map (fun s : Multiset Tree => (s.map w).sum)).sum + 1
  onto : ∀ g : Multiset (Multiset Tree), g.card = m → ∃ a, root a = g

namespace Realization
open Multiset

inductive Raw where
  | node (n : ℕ) (g : List (List Raw))

def weight : Raw → ℕ
  | .node n _ => n

noncomputable def pack (g : Multiset (Multiset Raw)) : Raw :=
  .node ((g.map (fun s => (s.map weight).sum)).sum + 1) (g.map toList).toList

private theorem toList_inj {α : Type} : Function.Injective (@Multiset.toList α) := by
  intro x y h
  have eq := congrArg (fun l : List α => (l : Multiset α)) h
  simpa using eq

theorem pack_inj : Function.Injective pack := by
  intro g h eq
  have key := (Raw.node.inj eq).2
  exact map_injective toList_inj (toList_inj key)

inductive Good (m : ℕ) : Raw → Prop where
  | build (g : Multiset (Multiset Raw)) (size : g.card = m)
      (sub : ∀ s ∈ g, ∀ a ∈ s, Good m a) : Good m (pack g)

abbrev Tree (m : ℕ) := {a : Raw // Good m a}
abbrev Groups (m : ℕ) := Multiset (Multiset (Tree m))

variable {m : ℕ}

def forget (g : Groups m) : Multiset (Multiset Raw) := g.map (map Subtype.val)

theorem forget_inj : Function.Injective (@forget m) :=
  map_injective (map_injective Subtype.val_injective)

theorem pack_good (g : Groups m) (hg : g.card = m) : Good m (pack (forget g)) := by
  refine Good.build _ (by simpa [forget] using hg) ?_
  intro s hs a ha
  obtain ⟨t,_,rfl⟩ := mem_map.mp hs
  obtain ⟨x,_,rfl⟩ := mem_map.mp ha
  exact x.property

private theorem lift_map {α β : Type} (f : α → β) (s : Multiset β)
    (h : ∀ b ∈ s, ∃ a, f a = b) : ∃ t : Multiset α, t.map f = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons b s ih =>
    obtain ⟨a,rfl⟩ := h b (mem_cons_self _ _)
    obtain ⟨t,rfl⟩ := ih (fun x hx => h _ (mem_cons_of_mem hx))
    exact ⟨a ::ₘ t, by simp⟩

theorem represents (a : Tree m) : ∃ g : Groups m, g.card = m ∧ a.val = pack (forget g) := by
  obtain ⟨a,ha⟩ := a
  cases ha with
  | build r size sub =>
    have ex : ∀ s ∈ r, ∃ t : Multiset (Tree m), t.map Subtype.val = s := by
      intro s hs
      exact lift_map _ s (fun a ha => ⟨⟨a,sub s hs a ha⟩,rfl⟩)
    obtain ⟨g,eq⟩ := lift_map _ r ex
    change forget g = r at eq
    refine ⟨g, ?_, by rw [eq]⟩
    rw [← eq] at size
    simpa [forget] using size

noncomputable def root (a : Tree m) : Groups m := (represents a).choose

theorem root_spec (a : Tree m) : (root a).card = m ∧ a.val = pack (forget (root a)) :=
  (represents a).choose_spec

theorem root_inj : Function.Injective (@root m) := by
  intro a b eq
  apply Subtype.ext
  rw [(root_spec a).2, (root_spec b).2, eq]

theorem root_onto (g : Groups m) (hg : g.card = m) : ∃ a, root a = g := by
  let a : Tree m := ⟨pack (forget g),pack_good g hg⟩
  exact ⟨a,forget_inj (pack_inj (root_spec a).2.symm)⟩

theorem root_weight (a : Tree m) :
    weight a.val =
      ((root a).map (fun s => (s.map (fun b => weight b.val)).sum)).sum + 1 := by
  conv => lhs; rw [(root_spec a).2]
  simp [weight,pack,forget,map_map]

end Realization

open Realization in
noncomputable def canonical (m : ℕ) : Species m where
  Tree := Tree m
  w a := weight a.val
  root := Realization.root
  inj := root_inj
  rc a := (root_spec a).1
  rw := root_weight
  onto := root_onto

end KimPark
