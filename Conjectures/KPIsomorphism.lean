import Conjectures.KPGrades

/-! Locally colored trees, before and after quotienting.
A color at a node specifies one list of children. Component orders are
irrelevant, and the colors can be permuted independently at each node. -/
namespace KimPark

inductive Colored (m : ℕ) where
  | node (children : Fin m → List (Colored m))

inductive ForestIso {m : ℕ} : List (Colored m) → List (Colored m) → Prop where
  | nil : ForestIso [] []
  | cons {c d : Fin m → List (Colored m)} {xs ys : List (Colored m)}
      (σ : Equiv.Perm (Fin m)) (branches : ∀ i, ForestIso (c i) (d (σ i)))
      (tails : ForestIso xs ys) : ForestIso (.node c :: xs) (.node d :: ys)
  | perm {xs ys zs : List (Colored m)} (iso : ForestIso xs ys)
      (reorder : ys.Perm zs) : ForestIso xs zs

def TreeIso {m : ℕ} : Colored m → Colored m → Prop
  | .node c, .node d => ∃ σ : Equiv.Perm (Fin m), ∀ i, ForestIso (c i) (d (σ i))

variable {m : ℕ} (S : Species m) (norm : Colored m → S.Tree)
  (spec : ∀ c, S.root (norm (.node c)) =
    (Finset.univ : Finset (Fin m)).val.map (fun i => (↑((c i).map norm) : Multiset S.Tree)))
  (perm_values : ∀ f g : Fin m → S.Forest,
    (Finset.univ : Finset (Fin m)).val.map f = (Finset.univ : Finset (Fin m)).val.map g ↔
      ∃ σ : Equiv.Perm (Fin m), ∀ i, f i = g (σ i))

include spec perm_values

private theorem nodes_iff (c d : Fin m → List (Colored m)) :
    norm (.node c) = norm (.node d) ↔
      ∃ σ : Equiv.Perm (Fin m), ∀ i,
        (↑((c i).map norm) : Multiset S.Tree) = ↑((d (σ i)).map norm) := by
  rw [← S.inj.eq_iff, spec c, spec d]
  exact perm_values _ _

private theorem forest_sound {xs ys : List (Colored m)} (h : ForestIso xs ys) :
    (↑(xs.map norm) : Multiset S.Tree) = ↑(ys.map norm) := by
  induction h with
  | nil => rfl
  | @cons c d xs ys σ _ _ ih it =>
    have eq := (nodes_iff S norm spec perm_values c d).mpr ⟨σ,ih⟩
    change norm (.node c) ::ₘ (↑(xs.map norm) : Multiset S.Tree) =
      norm (.node d) ::ₘ (↑(ys.map norm) : Multiset S.Tree)
    rw [eq,it]
  | perm _ p ih => exact ih.trans (Multiset.coe_eq_coe.mpr (p.map norm))

private theorem forest_complete (xs ys : List (Colored m))
    (h : (↑(xs.map norm) : Multiset S.Tree) = ↑(ys.map norm)) :
    ForestIso xs ys := by
  classical
  revert ys
  refine Colored.rec_1
    (motive_1 := fun x => ∀ y, norm x = norm y → TreeIso x y)
    (motive_2 := fun s => ∀ t, (↑(s.map norm) : Multiset S.Tree) = ↑(t.map norm) →
      ForestIso s t) ?_ ?_ ?_ xs
  · intro c ih y eq
    cases y with
    | node d =>
      obtain ⟨σ,branches⟩ := (nodes_iff S norm spec perm_values c d).mp eq
      exact ⟨σ,fun i => ih i _ (branches i)⟩
  · intro t ht
    have e : t = [] := List.map_eq_nil_iff.mp (Multiset.coe_eq_coe.mp ht.symm).eq_nil
    rw [e]
    exact .nil
  · intro x s ix is' t ht
    have perm := Multiset.coe_eq_coe.mp ht
    have mem : norm x ∈ t.map norm := perm.mem_iff.mp (by simp)
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
    have reorder := List.perm_cons_erase hy
    have both := perm.trans (reorder.map norm)
    rw [List.map_cons, List.map_cons, eq] at both
    have tails := is' _ (Multiset.coe_eq_coe.mpr both.cons_inv)
    have heads := ix y eq.symm
    refine ForestIso.perm ?_ reorder.symm
    cases x with
    | node c =>
      cases y with
      | node d =>
        obtain ⟨σ,branches⟩ := heads
        exact .cons σ branches tails

theorem forestIso_iff (xs ys : List (Colored m)) :
    ForestIso xs ys ↔ (↑(xs.map norm) : Multiset S.Tree) = ↑(ys.map norm) :=
  ⟨forest_sound S norm spec perm_values, forest_complete S norm spec perm_values xs ys⟩

theorem treeIso_iff (x y : Colored m) : TreeIso x y ↔ norm x = norm y := by
  cases x with
  | node c =>
    cases y with
    | node d =>
      rw [nodes_iff S norm spec perm_values, TreeIso]
      exact exists_congr fun σ => forall_congr' fun i =>
        forestIso_iff S norm spec perm_values (c i) (d (σ i))

end KimPark
