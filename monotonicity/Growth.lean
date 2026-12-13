import GrowthTail
import GrowthFinite

/-! Strict growth of the Kim–Park ratios for every order starting at two.
All quantities are the original quotient counts. No external certificates,
analytic hypotheses or asymptotic thresholds occur in the statement. -/
noncomputable section
namespace KimPark.Increment
open Set KimPark.Sharp

/-- At the shared endpoint either proof applies. -/
private theorem all_cases (m n : ℕ) (hm : 3 ≤ m) (hn : 2 ≤ n) : KPGrowthWide.Growth m n :=
  (le_total n 2200).elim (finite_cases m n hm hn) (fun h => Or.inr (analytic_strict m n hm h))

/-- Both bounds are attained and each has a unique extremizer. -/
theorem sharp_growth (m n : ℕ) (hm : 3 ≤ m) (hn : 2 ≤ n) :
    let D := (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ))
    25/42 ≤ D ∧ D ≤ 480/133 ∧
    (D = 25/42 ↔ m = 4 ∧ n = 5) ∧ (D = 480/133 ↔ m = 4 ∧ n = 6) :=
  classify (all_cases m n hm hn)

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
  have h := (all_cases (n+3) n (by omega) hn).resolve_left (by omega)
  unfold KPGrowthWide.changeAt at h
  rwa [stabilize (m := n+3) (n := n+1) (by omega) (by omega),
    stabilize (m := n+3) (n := n) (by omega) (by omega)] at h

theorem unrestricted_growth (n : ℕ) (hn : 2 ≤ n) :
    1/100 < (n:ℝ)^2 * (unrestrictedRatio (n+1) - unrestrictedRatio n) ∧
      (n:ℝ)^2 * (unrestrictedRatio (n+1) - unrestrictedRatio n) < 20 :=
  paper_increment (unrestricted_sharp_growth n hn)

theorem unrestricted_strict_growth : StrictMonoOn unrestrictedRatio (Ici 2) :=
  strict_of_growth unrestricted_growth

theorem unrestricted_initial : unrestrictedRatio 1 = 1 ∧ unrestrictedRatio 2 = 1 := by
  obtain ⟨a,b⟩ := initial 3 (by decide)
  rw [← stabilize (m := 3) (n := 1) (by decide) (by decide),
    ← stabilize (m := 3) (n := 2) (by decide) (by decide),a,b]
  norm_num

end KimPark.Increment
