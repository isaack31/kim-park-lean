import GrowthApproach
import GrowthLimit
import Lean.Util.CollectAxioms

/-! Theorem 1 for the original finite quotients and the stabilized
diagonal. In each case r is characterized by actual convergence and
the sum at r is the forest value occurring in the limiting ratio. -/
noncomputable section
namespace KimPark.Increment
open Real MeasureTheory Set KimPark.Sharp Filter Topology
set_option maxHeartbeats 1300000

theorem finite_theorem (m : ℕ) (hm : 3 ≤ m) :
    ratio m 1 = 1 ∧ ratio m 2 = 1 ∧ StrictMonoOn (ratio m) (Ici 2) ∧
    (∀ n : ℕ, 2 ≤ n →
      1/100 < (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) ∧
        (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) < 20) ∧
    ∃ r y : ℝ, 0 < r ∧ 0 < y ∧
      (∀ x : ℝ, 0 ≤ x → (Summable (row (F m) x) ↔ x ≤ r)) ∧
      HasSum (row (F m) r) y ∧ 1/(r*y) < sSup ratios ∧
      Tendsto (fun n => (ratio m n:ℝ)) atTop (𝓝 (1/(r*y))) ∧
      ∀ n : ℕ, 2 ≤ n → 1/(100*(n:ℝ)) < 1/(r*y)-(ratio m n:ℝ) ∧
        1/(r*y)-(ratio m n:ℝ) < 20/((n:ℝ)-1) := by
  obtain ⟨r,η,d⟩ := real_parameters m hm
  obtain ⟨a,b⟩ := initial m hm
  exact ⟨a,b,strict_growth m hm,fun n => growth m n hm,
    r,exp η,d.series.positive,exp_pos _,radius_iff d hm,d.series.forests,
    below_unrestricted d hm,gap_of_lub (fun n => growth m n hm) (finite_lub d hm)⟩

theorem unrestricted_theorem :
    unrestrictedRatio 1 = 1 ∧ unrestrictedRatio 2 = 1 ∧
    StrictMonoOn unrestrictedRatio (Ici 2) ∧
    (∀ n : ℕ, 2 ≤ n →
      1/100 < (n:ℝ)^2*(unrestrictedRatio (n+1) - unrestrictedRatio n) ∧
        (n:ℝ)^2*(unrestrictedRatio (n+1) - unrestrictedRatio n) < 20) ∧
    ∃ r y : ℝ, 0 < r ∧ 0 < y ∧
      (∀ x : ℝ, 0 ≤ x → (Summable (row forest x) ↔ x ≤ r)) ∧
      HasSum (row forest r) y ∧ sSup ratios = 1/(r*y) ∧
      2.3218642644 < 1/(r*y) ∧ 1/(r*y) < 2.3218642648 ∧
      Tendsto unrestrictedRatio atTop (𝓝 (1/(r*y))) ∧
      ∀ n : ℕ, 2 ≤ n → 1/(100*(n:ℝ)) < 1/(r*y)-unrestrictedRatio n ∧
        1/(r*y)-unrestrictedRatio n < 20/((n:ℝ)-1) := by
  obtain ⟨r,η,b,_,s,radius,lub,_,lo,hi⟩ := KimPark.Sharp.sharp
  have eq := lub.csSup_eq ⟨_,3,1,by decide,by decide,rfl⟩
  have lim := unrestricted_limit
  rw [eq] at lim
  exact ⟨unrestricted_initial.1,unrestricted_initial.2,unrestricted_strict_growth,
    unrestricted_growth,r,exp η,by linarith [b.left],exp_pos _,radius,s,eq,lo,hi,lim⟩

-- Fail the build on any unexpected transitive axiom, including in the
-- general probability lemmas of the paper and both equality cases.
open Lean in
run_cmd do
  for name in [``minorant, ``moment_determinant, ``increment_of_moments,
               ``finite_growth, ``analytic_growth, ``analytic_strict,
               ``initial, ``growth, ``strict_growth, ``sharp_growth, ``finite_theorem,
               ``unrestricted_initial, ``unrestricted_growth, ``unrestricted_strict_growth,
               ``unrestricted_sharp_growth, ``unrestricted_theorem] do
    let used ← collectAxioms name
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"{name} : {used}"

end KimPark.Increment
