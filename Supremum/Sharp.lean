import Conclusion
import Box3
import Box4
import Box5
import Box6
import Box7
import Box8
import Box9
import Box10
import Box11

/-! The least uniform upper bound for locally coloured rooted forests.
All inequalities here are about the original quotients. The auxiliary
arrays, cycle estimates and critical point witnesses are constructed
in the proof. -/
noncomputable section
namespace KimPark.Sharp
open Real

theorem all_endpoints (m : ℕ) (hm : 3 ≤ m) :
    ∃ a b c d : ℝ, FiniteTests m a b c d := by
  by_cases h : 11 ≤ m
  · exact ⟨_,_,_,_,(Cert.Case11.proof h).tests⟩
  have cases : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,_,Cert.Case3.proof.tests⟩
  · exact ⟨_,_,_,_,Cert.Case4.proof.tests⟩
  · exact ⟨_,_,_,_,Cert.Case5.proof.tests⟩
  · exact ⟨_,_,_,_,Cert.Case6.proof.tests⟩
  · exact ⟨_,_,_,_,Cert.Case7.proof.tests⟩
  · exact ⟨_,_,_,_,Cert.Case8.proof.tests⟩
  · exact ⟨_,_,_,_,Cert.Case9.proof.tests⟩
  · exact ⟨_,_,_,_,Cert.Case10.proof.tests⟩

/-- The radius and the sum of the unrestricted forest series there
determine the supremum. Every finite-palette ratio is strictly smaller. -/
theorem sharp :
    ∃ ρ ξ : ℝ, Bracket ρ ξ ∧ UnrestrictedPoint ρ ξ ∧
      HasSum (row forest ρ) (exp ξ) ∧
      (∀ x : ℝ, 0 ≤ x → (Summable (row forest x) ↔ x ≤ ρ)) ∧
      IsLUB ratios (1/(ρ*exp ξ)) ∧ (∀ x ∈ ratios, x < 1/(ρ*exp ξ)) ∧
      2.3218642644 < 1/(ρ*exp ξ) ∧ 1/(ρ*exp ξ) < 2.3218642648 :=
  sharp_of_finite_tests all_endpoints

/-- A direct optimality statement. Every smaller candidate fails for
some pair of finite indices, and equality is never attained. -/
theorem optimal_constant :
    2.3218642644 < sSup ratios ∧ sSup ratios < 2.3218642648 ∧
    (∀ m n : ℕ, 3 ≤ m → 1 ≤ n → (ratio m n : ℝ) < sSup ratios) ∧
    ∀ c : ℝ, c < sSup ratios → ∃ m n : ℕ, 3 ≤ m ∧ 1 ≤ n ∧ c < (ratio m n : ℝ) := by
  obtain ⟨ρ,ξ,_,_,_,_,lub,strict,lo,hi⟩ := sharp
  have ne : ratios.Nonempty := ⟨_,3,1,by decide,by decide,rfl⟩
  have e := lub.csSup_eq ne
  rw [e]
  refine ⟨lo,hi,fun m n hm hn => strict _ ⟨m,n,hm,hn,rfl⟩,?_⟩
  intro c hc
  by_contra z
  apply hc.not_ge
  apply lub.2
  rintro _ ⟨m,n,hm,hn,rfl⟩
  exact le_of_not_gt (fun h => z ⟨m,n,hm,hn,h⟩)

/-- The unrestricted coefficient at each order already occurs at a
finite palette of size max 3 j. -/
theorem unrestricted_strict (j : ℕ) : (groups j:ℝ) / forest j < sSup ratios := by
  let m := max 3 j
  have h : 3 ≤ m := le_max_left _ _
  have t := optimal_constant.2.2.1 m (j+1) h (by omega)
  obtain ⟨a,b⟩ := diagonal m j (le_max_right _ _)
  rwa [realRatio,a,b] at t

end KimPark.Sharp

open Lean in
run_cmd do
  for name in [``KimPark.Sharp.all_endpoints, ``KimPark.Sharp.sharp,
               ``KimPark.Sharp.optimal_constant, ``KimPark.Sharp.unrestricted_strict] do
    let used ← collectAxioms name
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"{name} : {used}"

#print axioms KimPark.Sharp.sharp
#print axioms KimPark.Sharp.optimal_constant
#print axioms KimPark.Sharp.unrestricted_strict
