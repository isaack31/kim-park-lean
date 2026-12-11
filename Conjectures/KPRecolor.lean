import Mathlib.Data.Fintype.EquivFin

/-! A colour at one vertex carries a forest of children (possibly empty).
The lemmas apply to arbitrary values, with no finiteness assumption on their type. -/

namespace KimPark
variable {α : Type*} {m : ℕ}

private theorem fiber_card [DecidableEq α] (f : Fin m → α) (a : α) :
    Fintype.card {i // f i = a} = (Finset.univ.val.map f).count a := by
  rw [Fintype.card_subtype, Multiset.count_map, ← Finset.filter_val]
  simp only [Finset.card, eq_comm (a := a)]

/-- Forgetting the colour names identifies precisely the tuples related
by a single permutation, even when some forests occur repeatedly. -/
theorem recolor_iff (f g : Fin m → α) :
    Finset.univ.val.map f = Finset.univ.val.map g ↔
      ∃ σ : Equiv.Perm (Fin m), ∀ i, f i = g (σ i) := by
  classical
  constructor
  · intro h
    let e : ∀ a : α, {i // f i = a} ≃ {i // g i = a} := fun a =>
      Fintype.equivOfCardEq (by rw [fiber_card, fiber_card, h])
    exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  · rintro ⟨σ, h⟩
    have hu := congrArg Finset.val (Finset.map_univ_equiv σ)
    rw [Finset.map_val, Equiv.coe_toEmbedding] at hu
    have hf : f = g ∘ σ := funext h
    rw [hf, ← Multiset.map_map, hu]

/-- Every multiset of m forests can be assigned to the m colours. -/
theorem recolor_surjective (s : Multiset α) (hs : s.card = m) :
    ∃ f : Fin m → α, Finset.univ.val.map f = s := by
  rw [← hs, ← Multiset.length_toList]
  exact ⟨s.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩

end KimPark
