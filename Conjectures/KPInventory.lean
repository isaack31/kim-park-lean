import Conjectures.KPStable

/-! Any Euler recurrence on positive weights can be lifted to a Newton
recurrence on the number of components. Use v n distinct objects of
weight n+1 and identify coefficients by uniqueness. -/
noncomputable section
namespace KimPark.Sharp
open Finset KPLower KPFinite KPMark
open scoped Classical
set_option maxHeartbeats 1300000

structure EulerLaw (v b : ℕ → ℕ) : Prop where
  start : b 0 = 1
  step : ∀ n, n * b n = msetTerm (Z v) b n

namespace Inventory
variable (v : ℕ → ℕ)
abbrev Item := Σ i : ℕ, Fin (v i)
def weight (a : Item v) := a.1 + 1
lemma pos (a : Item v) : 0 < weight v a := Nat.succ_pos _

def grade : ℕ → Finset (Item v)
  | 0 => ∅
  | i+1 => univ.image (fun a : Fin (v i) => (⟨i,a⟩ : Item v))

lemma grade_size : (fun i => (grade v i).card) = Z v := by
  funext n
  cases n with
  | zero => simp [grade,Z]
  | succ i =>
    have h : Function.Injective (fun a : Fin (v i) => (⟨i,a⟩ : Item v)) := by
      intro a b e
      simpa using e
    simp [grade,card_image_of_injective _ h,Z]

lemma grade_mem (n : ℕ) (a : Item v) : a ∈ grade v n ↔ weight v a = n := by
  cases n with
  | zero => simp [grade,weight]
  | succ i =>
    rcases a with ⟨j,a⟩
    simp only [grade,mem_image,mem_univ,true_and,weight,Nat.succ.injEq]
    constructor
    · rintro ⟨b,e⟩
      exact (congrArg Sigma.fst e).symm
    · rintro rfl
      exact ⟨a,rfl⟩

lemma bounded (n : ℕ) : ∃ U : Finset (Item v), ∀ a, weight v a ≤ n → a ∈ U :=
  ⟨(range (n+1)).biUnion (grade v), fun a h =>
    mem_biUnion.mpr ⟨weight v a,mem_range.mpr (by omega),(grade_mem v _ a).mpr rfl⟩⟩

lemma sets_bounded (n : ℕ) :
    ∃ U : Finset (Multiset (Item v)), ∀ s, wt (weight v) s ≤ n → s ∈ U := by
  obtain ⟨U,h⟩ := bounded v n
  exact ⟨lists U n, fun s hs => lists_mem ((length_bound (pos v) s).trans hs)
    (fun a ha => h a ((le_wt (weight v) ha).trans hs))⟩

def sets (n : ℕ) := (finite_grade _ (sets_bounded v) n).choose
@[simp] lemma mem_sets (n : ℕ) (s : Multiset (Item v)) :
    s ∈ sets v n ↔ wt (weight v) s = n :=
  (finite_grade _ (sets_bounded v) n).choose_spec s

abbrev parts := KimPark.fixed (weight v) (bounded v)
def total (n : ℕ) := (sets v n).card
def L (j n : ℕ) := (parts v j n).card

lemma law : EulerLaw v (total v) := by
  constructor
  · have h : sets v 0 = {0} := by
      ext s
      rw [mem_sets,mem_singleton]
      exact ⟨fun e => Multiset.card_eq_zero.mp
        (((length_bound (pos v) s).trans e.le).antisymm (Nat.zero_le _)),fun e => by simp [e]⟩
    simp [total,h]
  · intro n
    rw [← grade_size v]
    exact count_msets _ (grade v) (sets v) (grade_mem v) (mem_sets v) (pos v) n

lemma groupL (j n : ℕ) : j * L v j n = groupTerm (Z v) (L v) j n := by
  rw [← grade_size v]
  exact count_groups _ (grade v) (parts v) (grade_mem v) (mem_fixed _ _) j n

lemma emptyL (n : ℕ) : L v 0 n = if n = 0 then 1 else 0 := by
  have eq : parts v 0 n = if n = 0 then {0} else ∅ := by
    ext s
    rw [parts,mem_fixed,Multiset.card_eq_zero]
    split <;> simp_all [eq_comm]
  rw [L,eq]
  split <;> simp

end Inventory

lemma EulerLaw.identify {v b : ℕ → ℕ} (h : EulerLaw v b) : b = Inventory.total v := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      rw [h.start,(Inventory.law v).start]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
    rw [h.step,(Inventory.law v).step]
    apply Decode.sum_eq
    intro i hi _
    apply Decode.sum_eq
    intro k hk _
    have := Nat.mul_pos hi hk
    rw [ih (n-i*k) (by omega)]

end KimPark.Sharp
