import Conjectures.KPModels
import Conjectures.KPNormal

/-!
Kim and Park, Conjecture 4.2 (arXiv:2612.15972v1).
Count the quotient by local colour permutations and rooted isomorphisms,
at fixed vertex count. All hypotheses of KimPark.bounds are discharged.
-/
noncomputable section
namespace KimPark

section Classification
variable {α β : Type} (rel : α → α → Prop) (f : α → β)
  (eqv : ∀ a b, rel a b ↔ f a = f b)

/-- The relation itself defines the quotient. A complete invariant proves
its reflexivity, symmetry and transitivity. -/
def orbit : Setoid α where
  r := rel
  iseqv := ⟨fun a => (eqv a a).mpr rfl,
    fun {a b} h => (eqv b a).mpr ((eqv a b).mp h).symm,
    fun {a b c} h k => (eqv a c).mpr (((eqv a b).mp h).trans ((eqv b c).mp k))⟩

def classify (onto : Function.Surjective f) : Quotient (orbit rel f eqv) ≃ β := by
  letI : Setoid α := orbit rel f eqv
  let g : Quotient (orbit rel f eqv) → β :=
    Quotient.lift f (fun a b h => (eqv a b).mp h)
  apply Equiv.ofBijective g
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    exact Quotient.sound ((eqv a b).mpr h)
  · intro b
    obtain ⟨a,rfl⟩ := onto b
    exact ⟨⟦a⟧,rfl⟩
end Classification

/-- Rooted trees before quotienting, with one list of children per colour. -/
abbrev TreeRep (m n : ℕ) := {t : Colored m // vertices t = n}
abbrev ForestRep (m n : ℕ) := {s : List (Colored m) // order s = n}

variable (m n : ℕ)

def treeMap (x : TreeRep m n) : ↥((canonical m).trees n) :=
  ⟨(canonical m).norm x.val, ((canonical m).mem_trees ..).mpr
    (((canonical m).wt_norm x.val).trans x.property)⟩

def forestMap (x : ForestRep m n) : ↥((canonical m).forests n) :=
  ⟨(canonical m).normalize x.val, ((canonical m).mem_forests ..).mpr
    (((canonical m).wt_normalize x.val).trans x.property)⟩

theorem treeMap_iff (x y : TreeRep m n) :
    TreeIso x.val y.val ↔ treeMap m n x = treeMap m n y := by
  rw [(canonical m).iso_tree]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem forestMap_iff (x y : ForestRep m n) :
    ForestIso x.val y.val ↔ forestMap m n x = forestMap m n y := by
  rw [(canonical m).iso_forest]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

def treeSetoid : Setoid (TreeRep m n) :=
  orbit (fun x y => TreeIso x.val y.val) (treeMap m n)
    (treeMap_iff m n)

def forestSetoid : Setoid (ForestRep m n) :=
  orbit (fun x y => ForestIso x.val y.val) (forestMap m n)
    (forestMap_iff m n)

abbrev TreeClasses := Quotient (treeSetoid m n)
abbrev ForestClasses := Quotient (forestSetoid m n)

def treeEquiv : TreeClasses m n ≃ ↥((canonical m).trees n) := by
  refine classify (fun x y => TreeIso x.val y.val) (treeMap m n)
    (treeMap_iff m n) ?_
  rintro ⟨a,ha⟩
  obtain ⟨x,rfl⟩ := (canonical m).norm_onto a
  rw [Species.mem_trees, Species.wt_norm] at ha
  exact ⟨⟨x,ha⟩,rfl⟩

def forestEquiv : ForestClasses m n ≃ ↥((canonical m).forests n) := by
  refine classify (fun x y => ForestIso x.val y.val) (forestMap m n)
    (forestMap_iff m n) ?_
  rintro ⟨a,ha⟩
  obtain ⟨x,rfl⟩ := (canonical m).normalize_onto a
  rw [Species.mem_forests, Species.wt_normalize] at ha
  exact ⟨⟨x,ha⟩,rfl⟩

instance treesFinite : Fintype (TreeClasses m n) :=
  Fintype.ofEquiv _ (treeEquiv m n).symm

instance forestsFinite : Fintype (ForestClasses m n) :=
  Fintype.ofEquiv _ (forestEquiv m n).symm

theorem treeCard : Fintype.card (TreeClasses m n) = (canonical m).T n :=
  (Fintype.card_congr (treeEquiv m n)).trans (Fintype.card_coe _)

theorem forestCard : Fintype.card (ForestClasses m n) = (canonical m).F n :=
  (Fintype.card_congr (forestEquiv m n)).trans (Fintype.card_coe _)

/-- Both inequalities, with no counting model or coefficient assumptions. -/
theorem conjecture_4_2 (hm : 3 ≤ m) :
    (∀ n, 12 ≤ n → 2 * Fintype.card (ForestClasses m (n-1)) < Fintype.card (TreeClasses m n)) ∧
    (∀ n, 1 ≤ n → Fintype.card (TreeClasses m n) < 3 * Fintype.card (ForestClasses m (n-1))) := by
  simp only [treeCard, forestCard]
  exact canonical_bounds m hm

/-- With three colours the strict lower bound fails at eleven vertices. -/
theorem threshold_optimal :
    Fintype.card (TreeClasses 3 11) < 2 * Fintype.card (ForestClasses 3 10) ∧
    2 * Fintype.card (ForestClasses 3 11) < Fintype.card (TreeClasses 3 12) := by
  simp only [treeCard, forestCard, Species.tree]
  exact sharp_three (canonical 3).recurs

/-- Exact cardinalities on the two sides of the cutoff. -/
theorem threshold_counts :
    Fintype.card (TreeClasses 3 11) = 34395 ∧
    2 * Fintype.card (ForestClasses 3 10) = 34400 ∧
    Fintype.card (TreeClasses 3 12) = 123998 ∧
    2 * Fintype.card (ForestClasses 3 11) = 122806 := by
  simp only [treeCard, forestCard, Species.tree, KPLower.Z]
  have h := (canonical 3).recurs.unique (certified KPFinite.rows3 (by decide) (by decide))
  rw [(h 10 (by decide)).1, (h 11 (by decide)).1, (h 10 (by decide)).2 3 le_rfl,
    (h 11 (by decide)).2 3 le_rfl]
  exact KPFinite.threshold

/-- Uniform improvement of the upper constant, including the small trees. -/
theorem upper_2834 (hm : 3 ≤ m) (hn : 1 ≤ n) :
    500 * Fintype.card (TreeClasses m n) < 1417 * Fintype.card (ForestClasses m (n-1)) := by
  rw [treeCard, forestCard, Species.tree]
  cases n with
  | zero => omega
  | succ j => exact upper_scaled (full_model (canonical m) hm) j

/-- All other ratios are separated from the minimum by a uniform gap. -/
theorem lower_202 (hm : 3 ≤ m) (hn : 12 ≤ n) (hne : ¬ (m = 3 ∧ n = 12)) :
    101 * Fintype.card (ForestClasses m (n-1)) < 50 * Fintype.card (TreeClasses m n) := by
  rw [treeCard, forestCard, Species.tree]
  cases n with
  | zero => omega
  | succ j => exact strong_lower canonical m hm j (by omega) (by omega)

def ratio (m n : ℕ) : ℚ :=
  (Fintype.card (TreeClasses m n) : ℚ) / Fintype.card (ForestClasses m (n-1))

private theorem positive_denominator (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (0 : ℚ) < Fintype.card (ForestClasses m (n-1)) := by
  have h := (conjecture_4_2 m hm).2 n hn
  exact_mod_cast (show 0 < Fintype.card (ForestClasses m (n-1)) by omega)

theorem ratio_upper (hm : 3 ≤ m) (hn : 1 ≤ n) : ratio m n < 1417/500 := by
  unfold ratio
  rw [div_lt_div_iff₀ (positive_denominator m n hm hn) (by norm_num), mul_comm _ (500 : ℚ)]
  exact_mod_cast upper_2834 m n hm hn

theorem ratio_gap (hm : 3 ≤ m) (hn : 12 ≤ n) (hne : ¬ (m = 3 ∧ n = 12)) :
    101/50 < ratio m n := by
  unfold ratio
  rw [div_lt_div_iff₀ (by norm_num) (positive_denominator m n hm (by omega)),
      mul_comm _ (50 : ℚ)]
  exact_mod_cast lower_202 m n hm hn hne

/-- The best possible lower constant and its unique equality case. -/
theorem minimum_ratio (hm : 3 ≤ m) (hn : 12 ≤ n) :
    123998/61403 ≤ ratio m n ∧ (ratio m n = 123998/61403 ↔ m = 3 ∧ n = 12) := by
  by_cases e : m = 3 ∧ n = 12
  · obtain ⟨rfl,rfl⟩ := e
    obtain ⟨_,_,trees,forests⟩ := threshold_counts
    have h : Fintype.card (ForestClasses 3 11) = 61403 := by omega
    simp [ratio, trees, h]
  · have hh := lt_trans (show (123998:ℚ)/61403 < 101/50 by norm_num) (ratio_gap m n hm hn e)
    exact ⟨hh.le,iff_of_false hh.ne' e⟩

end KimPark
