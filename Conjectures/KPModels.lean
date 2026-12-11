import Conjectures.KPGrowth
import Conjectures.KPEnumeration
import Conjectures.KPMarked
import Conjectures.KPExp
import Conjectures.KPTerms
import Conjectures.KPInitial
import Conjectures.KPCompare

/-! All inputs to the analytic inequalities come from the recursive species. -/
noncomputable section
namespace KimPark
open KPLower KPFinite

namespace Species
variable {m : ℕ} (S : Species m)

theorem sizes (hm : 3 ≤ m) : (∃ a, S.w a = 1) ∧ (∃ a, S.w a = 2) := by
  have one := (initial_values hm S.f0 S.b0 S.weightF S.weightB).2.2.2
  have ex (i : ℕ) (h : S.B m i = 1) : ∃ a, S.w a = i+1 := by
    have hc : S.T (i+1) = 1 := by rw [S.tree]; exact h
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (S.trees (i+1)).card from lt_of_lt_of_eq Nat.one_pos hc.symm)
    exact ⟨a,(S.mem_trees ..).mp ha⟩
  exact ⟨ex 0 (S.b0 m),ex 1 one⟩

theorem counting (hm : 3 ≤ m)
    (g : ∀ i, 2 * S.F (i+3) + 2 * S.F (i+2) ≤ S.F (i+4)) :
    Counting S.F (S.B m) (S.B (m-1)) (Cycles.Q S.F S.B m) (Cycles.J (Z (S.B m))) := by
  obtain ⟨one,two,three,_⟩ := initial_values hm S.f0 S.b0 S.weightF S.weightB
  have r0 : rat S.F 0 = 1 := by simp [rat, S.f0]
  have r1 : rat S.F 1 = 1 := by simp [rat, one]
  have r2 : rat S.F 2 = 2 := by simp [rat, two]
  have r3 : rat S.F 3 = 5 := by simp [rat, three]
  have rg (i : ℕ) : 2 * rat S.F (i+3) + 2 * rat S.F (i+2) ≤ rat S.F (i+4) := by
    unfold rat
    exact_mod_cast g i
  obtain ⟨pos,dbl⟩ := KPUpper.growth _ r0 r1 r2 r3 rg
  obtain ⟨dF,dB,hr,hq,hp⟩ := cycle_bounds hm S.weightF (fun j n _ => S.weightB j n)
    (fun j k h _ => S.mono j k h) S.T_le_F (KPUpper.J_le _ r0 r1 r2 r3 pos dbl)
  have jx (i : ℕ) : Cycles.J S.F i ≤ X S.F i := by
    cases i with
    | zero => exact le_rfl
    | succ i => exact Cycles.J_bound (KPUpper.J_le _ r0 r1 r2 r3 pos dbl) (i+1)
  have qx (i : ℕ) : Cycles.Q S.F S.B m i ≤ C (X S.F) (S.B m) i :=
    (Cycles.Q_bound (B := S.B) (fun j k h _ => S.mono j k h) S.F m le_rfl i).trans
      (C_mono jx _ i)
  exact ⟨⟨S.f0,S.b0 m,S.mono _ _ (by omega),S.forestPairs hm,S.treePairs,
      S.triples hm,dF,dB,hr,hq⟩,qx,S.extraPairs (S.sizes hm).1,one,two,three,g,S.marked hm (S.sizes hm).1,
      allGroups_of_deriv _ _ S.f0 (S.b0 _) hp⟩

end Species

theorem full_model {m : ℕ} (S : Species m) (hm : 3 ≤ m) :
    Counting S.F (S.B m) (S.B (m-1)) (Cycles.Q S.F S.B m) (Cycles.J (Z (S.B m))) := by
  obtain ⟨leaf,two⟩ := S.sizes hm
  exact S.counting hm (S.forest_growth hm leaf two)

section
variable (S : ∀ k, Species k)

private theorem domF (m : ℕ) (_ : 5 ≤ m) (j : ℕ) (hi : j ≤ N) :
    (S m).F j ≤ coeff fInf j :=
  compare_unbounded (f := fun k => (S k).F) (B := fun k => (S k).B)
    (fun k => (S k).weightF) (fun k => (S k).weightB)
    (fun k => (S k).f0) (fun k => (S k).b0) certifiedInf m j hi

private theorem domB (m : ℕ) (hm : 5 ≤ m) (j : ℕ) :
    (S 5).B 5 j ≤ (S m).B m j :=
  compare_five (f := fun k => (S k).F) (B := fun k => (S k).B)
    (fun k => (S k).weightF) (fun k => (S k).weightB)
    (fun k => (S k).f0) (fun k => (S k).b0) m hm j

theorem strong_lower (m : ℕ) (hm : 3 ≤ m) (j : ℕ) (lo : 11 ≤ j)
    (ne : ¬ (m = 3 ∧ j = 11)) : 101 * (S m).F j < 50 * (S m).B m j := by
  by_cases hi : j ≤ N
  · exact finite_margin (f := fun k => (S k).F) (b := fun k => (S k).B k)
      (prefix_of_recurrences (B := fun k => (S k).B) (fun k _ _ => (S k).recurs) certifiedInf)
      (domF S) (domB S) m hm j lo hi ne
  · have M := full_model (S m) hm
    exact large90 M.toModel M.room (mark_base M) (upper_scaled M) j (by unfold N at hi; omega)

theorem species_bounds (m : ℕ) (hm : 3 ≤ m) :
    (∀ n, 12 ≤ n → 2 * (S m).F (n-1) < (S m).T n) ∧
    (∀ n, 1 ≤ n → (S m).T n < 3 * (S m).F (n-1)) := by
  rw [(S m).tree]
  exact bounds (f := fun k => (S k).F) (B := fun k => (S k).B)
    (q := fun k => Cycles.Q (S k).F (S k).B k) (r := fun k => Cycles.J (Z ((S k).B k)))
    (fun k h => full_model (S k) h) (fun k _ _ => (S k).recurs) certifiedInf
    (domF S) (domB S) m hm

end

theorem canonical_bounds (m : ℕ) (hm : 3 ≤ m) :
    (∀ n, 12 ≤ n → 2 * (canonical m).F (n-1) < (canonical m).T n) ∧
    (∀ n, 1 ≤ n → (canonical m).T n < 3 * (canonical m).F (n-1)) :=
  species_bounds canonical m hm

end KimPark
