import GrowthTransfer
import GrowthFinite
import Lean.Util.CollectAxioms

/-! Strict growth of the Kim–Park ratios for every order starting at two.
All quantities are the original quotient counts. No external certificates,
analytic hypotheses or asymptotic thresholds occur in the statement. -/
noncomputable section
namespace KimPark.Increment
open Set KimPark.Sharp

/-- The overlap at order 2200 uses the same indexing in both proofs. -/
theorem sharp_growth (m n : ℕ) (hm : 3 ≤ m) (hn : 2 ≤ n) :
    let D := (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ))
    25/42 ≤ D ∧ D ≤ 480/133 ∧
    (D = 25/42 ↔ m = 4 ∧ n = 5) ∧ (D = 480/133 ↔ m = 4 ∧ n = 6) := by
  apply classify
  rcases le_total n 2200 with hi|lo
  · exact finite_cases m n hm hn hi
  · exact Or.inr (analytic_strict m n hm lo)

theorem growth (m n : ℕ) (hm : 3 ≤ m) (hn : 2 ≤ n) :
    1/100 < (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) ∧
      (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) < 20 := by
  obtain ⟨hl,hu,_⟩ := sharp_growth m n hm hn
  exact ⟨lt_of_lt_of_le (by norm_num) hl,lt_of_le_of_lt hu (by norm_num)⟩

/-- The first comparison is an equality, so the starting order is best possible. -/
theorem initial (m : ℕ) (hm : 3 ≤ m) : ratio m 1 = 1 ∧ ratio m 2 = 1 := by
  let S := canonical m
  obtain ⟨f,_,_,b⟩ := initial_values hm S.f0 S.b0 S.weightF S.weightB
  have eq (j : ℕ) (h : S.B m j = 1) (k : S.F j = 1) : ratio m (j+1) = 1 := by
    apply Rat.cast_injective (α := ℝ)
    rw [realRatio]
    change (S.B m j : ℝ) / S.F j = ((1 : ℚ):ℝ)
    simp [h,k]
  exact ⟨eq 0 (S.b0 m) S.f0,eq 1 b f⟩

/-- The order argument is common to the finite and unrestricted ratios. -/
theorem strict_of_growth {q : ℕ → ℝ}
    (inc : ∀ n : ℕ, 2 ≤ n →
      1/100 < (n:ℝ)^2*(q (n+1)-q n) ∧ (n:ℝ)^2*(q (n+1)-q n) < 20) :
    StrictMonoOn q (Ici 2) := by
  apply strictMonoOn_of_lt_succ ordConnected_Ici
  intro n _ hn _
  exact sub_pos.mp (pos_of_mul_pos_right (lt_trans (by norm_num) (inc n hn).1) (sq_nonneg _))

theorem strict_growth (m : ℕ) (hm : 3 ≤ m) : StrictMonoOn (ratio m) (Ici 2) := by
  intro i hi j hj hij
  exact (Rat.cast_lt (K := ℝ)).mp (strict_of_growth (q := fun k => (ratio m k:ℝ))
    (fun n => growth m n hm) hi hj hij)

/-- The unrestricted palette is the stabilized diagonal, with no limiting argument. -/
def unrestrictedRatio (n : ℕ) : ℝ := (groups (n-1) : ℝ) / forest (n-1)

private lemma stabilize {m n : ℕ} (hn : 1 ≤ n) (hm : n-1 ≤ m) :
    (ratio m n : ℝ) = unrestrictedRatio n := by
  obtain _|j := n
  · omega
  obtain ⟨a,b⟩ := diagonal m j hm
  simp only [realRatio,unrestrictedRatio,Nat.add_sub_cancel,a,b]

/-- At each order a palette larger than four realizes both diagonal ratios.
Neither extremum persists in the unrestricted model. -/
theorem unrestricted_sharp_growth (n : ℕ) (hn : 2 ≤ n) :
    25/42 < (n:ℝ)^2 * (unrestrictedRatio (n+1) - unrestrictedRatio n) ∧
      (n:ℝ)^2 * (unrestrictedRatio (n+1) - unrestrictedRatio n) < 480/133 := by
  have h := sharp_growth (n+3) n (by omega) hn
  dsimp only at h
  rw [stabilize (m := n+3) (n := n+1) (by omega) (by omega),
    stabilize (m := n+3) (n := n) (by omega) (by omega)] at h
  obtain ⟨hl,hu,el,eu⟩ := h
  exact ⟨hl.lt_of_ne (fun e => by have := el.mp e.symm; omega),
    hu.lt_of_ne (fun e => by have := eu.mp e; omega)⟩

theorem unrestricted_growth (n : ℕ) (hn : 2 ≤ n) :
    1/100 < (n:ℝ)^2 * (unrestrictedRatio (n+1) - unrestrictedRatio n) ∧
      (n:ℝ)^2 * (unrestrictedRatio (n+1) - unrestrictedRatio n) < 20 := by
  obtain ⟨l,u⟩ := unrestricted_sharp_growth n hn
  exact ⟨lt_trans (by norm_num) l,lt_trans u (by norm_num)⟩

theorem unrestricted_strict_growth : StrictMonoOn unrestrictedRatio (Ici 2) :=
  strict_of_growth unrestricted_growth

theorem unrestricted_initial : unrestrictedRatio 1 = 1 ∧ unrestrictedRatio 2 = 1 := by
  obtain ⟨a,b⟩ := initial 3 (by decide)
  rw [← stabilize (m := 3) (n := 1) (by decide) (by decide),
    ← stabilize (m := 3) (n := 2) (by decide) (by decide),a,b]
  norm_num

end KimPark.Increment

open Lean in
run_cmd do
  for name in [``KimPark.Increment.sharp_growth, ``KimPark.Increment.unrestricted_sharp_growth,
               ``KimPark.Increment.analytic_strict, ``KimPark.Increment.finite_growth, ``KimPark.Increment.analytic_growth,
               ``KimPark.Increment.growth, ``KimPark.Increment.initial,
               ``KimPark.Increment.strict_growth, ``KimPark.Increment.unrestricted_initial,
               ``KimPark.Increment.unrestricted_growth,
               ``KimPark.Increment.unrestricted_strict_growth] do
    let used ← collectAxioms name
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"{name} : {used}"

#print axioms KimPark.Increment.sharp_growth
#print axioms KimPark.Increment.unrestricted_sharp_growth
#print axioms KimPark.Increment.growth
#print axioms KimPark.Increment.strict_growth
#print axioms KimPark.Increment.unrestricted_growth
#print axioms KimPark.Increment.unrestricted_strict_growth
