import Conjectures.KPIsomorphism
import Conjectures.KPRecolor

/-! Local recolouring, normalization and vertex counts. -/
noncomputable section
namespace KimPark
open KPMark
variable {m : ℕ}

def vertices : Colored m → ℕ :=
  Colored.rec (motive_1 := fun _ => ℕ) (motive_2 := fun _ => ℕ)
    (fun _ children => ((Finset.univ : Finset (Fin m)).val.map children).sum + 1)
    0 (fun _ _ x n => x + n)

def order (xs : List (Colored m)) : ℕ := (xs.map vertices).sum

theorem vertices_node (c : Fin m → List (Colored m)) :
    vertices (.node c) = ((Finset.univ : Finset (Fin m)).val.map (fun i => order (c i))).sum + 1 := by
  let recList := Colored.rec_1 (m := m) (motive_1 := fun _ => ℕ) (motive_2 := fun _ => ℕ)
    (fun _ children => ((Finset.univ : Finset (Fin m)).val.map children).sum + 1)
    0 (fun _ _ x n => x + n)
  have he (xs : List (Colored m)) : recList xs = order xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (vertices x + ·) ih
  change ((Finset.univ : Finset (Fin m)).val.map (fun i => recList (c i))).sum + 1 = _
  simp_rw [he]

namespace Species
variable (S : Species m)

def join (f : Fin m → S.Forest) : S.Tree :=
  (S.onto ((Finset.univ : Finset (Fin m)).val.map f) (by simp)).choose

def norm : Colored m → S.Tree :=
  Colored.rec (motive_1 := fun _ => S.Tree) (motive_2 := fun _ => S.Forest)
    (fun _ children => S.join children) 0 (fun _ _ a s => a ::ₘ s)

def normalize (xs : List (Colored m)) : S.Forest := ↑(xs.map S.norm)

theorem norm_node (c : Fin m → List (Colored m)) :
    S.root (S.norm (.node c)) =
      (Finset.univ : Finset (Fin m)).val.map (fun i => S.normalize (c i)) := by
  let recList := Colored.rec_1 (m := m) (motive_1 := fun _ => S.Tree) (motive_2 := fun _ => S.Forest)
    (fun _ children => S.join children) 0 (fun _ _ a s => a ::ₘ s)
  have he (xs : List (Colored m)) : recList xs = S.normalize xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (Multiset.cons (S.norm x)) ih
  change S.root (S.join (fun i => recList (c i))) = _
  simp_rw [he]
  exact (S.onto _ (by simp)).choose_spec

theorem iso_tree (x y : Colored m) : TreeIso x y ↔ S.norm x = S.norm y :=
  treeIso_iff S S.norm S.norm_node recolor_iff x y

theorem iso_forest (xs ys : List (Colored m)) : ForestIso xs ys ↔ S.normalize xs = S.normalize ys :=
  forestIso_iff S S.norm S.norm_node recolor_iff xs ys

theorem wt_norm (t : Colored m) : S.w (S.norm t) = vertices t := by
  refine Colored.rec (motive_1 := fun t => S.w (S.norm t) = vertices t)
    (motive_2 := fun xs => wt S.w (S.normalize xs) = order xs) ?_ ?_ ?_ t
  · intro c ih
    rw [S.rw, S.norm_node, Multiset.map_map, vertices_node]
    exact congrArg (fun f : Fin m → ℕ => ((Finset.univ : Finset (Fin m)).val.map f).sum + 1)
      (funext ih)
  · rfl
  · intro x xs hx hxs
    change wt S.w (S.norm x ::ₘ S.normalize xs) = vertices x + order xs
    rw [wt_cons, hx, hxs]

theorem wt_normalize (xs : List (Colored m)) : wt S.w (S.normalize xs) = order xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change wt S.w (S.norm x ::ₘ S.normalize xs) = vertices x + order xs
    rw [wt_cons, S.wt_norm, ih]

private theorem lift_forest (s : S.Forest) (h : ∀ a ∈ s, ∃ t, S.norm t = a) :
    ∃ xs, S.normalize xs = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨[],rfl⟩
  | cons a s ih =>
    obtain ⟨t,ht⟩ := h a (by simp)
    obtain ⟨xs,hxs⟩ := ih (fun b hb => h b (by simp [hb]))
    exact ⟨t::xs, show S.norm t ::ₘ S.normalize xs = _ by rw [ht,hxs]⟩

theorem norm_onto : Function.Surjective S.norm := by
  suffices ∀ n, ∀ a, S.w a = n → ∃ t, S.norm t = a from fun a => this _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha
    obtain ⟨f,hf⟩ := recolor_surjective (S.root a) (S.rc a)
    have pre (i : Fin m) : ∃ xs, S.normalize xs = f i := by
      apply S.lift_forest
      intro b hb
      have hi : f i ∈ S.root a := by
        rw [← hf]
        exact Multiset.mem_map_of_mem f (by simp)
      have le := (le_wt S.w hb).trans (le_wt (wt S.w) hi)
      have eq : n = wt (wt S.w) (S.root a) + 1 := ha.symm.trans (S.rw a)
      exact ih (S.w b) (by omega) b rfl
    choose c hc using pre
    refine ⟨.node c, S.inj ?_⟩
    rw [S.norm_node, ← hf]
    exact congrArg (fun f : Fin m → S.Forest => (Finset.univ : Finset (Fin m)).val.map f)
      (funext hc)

theorem normalize_onto : Function.Surjective S.normalize :=
  fun s => S.lift_forest s (fun a _ => S.norm_onto a)

end Species
end KimPark
