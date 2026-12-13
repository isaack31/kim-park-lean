import Conjectures.KPGrowthBound
import Conjectures.KPCritical

/-! Actual convergence of the repetition series, uniformly for the full
range of radii used in the paper. -/
noncomputable section
namespace KimPark.Sharp

theorem finite_le_diag (m j : ℕ) : B m m j ≤ groups j :=
  ((mono (Nat.le_max_left m j) j).2).trans_eq (diagonal _ j (Nat.le_max_right m j)).2

def repetition (b : ℕ → ℕ) (x : ℝ) (k : ℕ) :=
  ∑' j : ℕ, (b j : ℝ) * (x^(j+1))^(k+2)

def cycleSum (b : ℕ → ℕ) (x : ℝ) :=
  ∑' k : ℕ, repetition b x k / (k+2:ℝ)

private lemma geometric_bound {b : ℕ → ℕ} (h : ∀ j, b j ≤ groups j)
    {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) (k j : ℕ) :
    (b j : ℝ) * (x^(j+1))^(k+2) ≤ (1/2:ℝ)^(j+1) * x^k := by
  have cap : (b j:ℝ) ≤ (8:ℝ)^(j+1) := by
    exact_mod_cast (h j).trans ((groups_le_next j).trans (majorant _))
  have small : 8*x^2 ≤ 1/2 := by nlinarith
  calc
    _ ≤ (8:ℝ)^(j+1) * (x^(j+1))^(k+2) :=
      mul_le_mul_of_nonneg_right cap (by positivity)
    _ = (8*x^2)^(j+1) * x^((j+1)*k) := by
      rw [mul_pow,← pow_mul,← pow_mul,mul_assoc,← pow_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) small _)
      (pow_le_pow_of_le_one p (by linarith) (by nlinarith)) (by positivity) (by positivity)

def cycles {b : ℕ → ℕ} (h : ∀ j, b j ≤ groups j)
    {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) : CyclesAt b x (cycleSum b x) := by
  have base : HasSum (fun j : ℕ => (1/2:ℝ)^(j+1)) 1 := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right (1/2)
    norm_num at hg
    simpa [pow_succ] using hg
  have inner (k : ℕ) : HasSum (fun j : ℕ => (b j : ℝ)*(x^(j+1))^(k+2)) (repetition b x k) :=
    (Summable.of_nonneg_of_le (fun _ => by positivity) (geometric_bound h p q k)
      (base.mul_right (x^k)).summable).hasSum
  refine ⟨repetition b x,inner,?_⟩
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le ?_ ?_ (summable_geometric_of_lt_one p (by linarith))
  · intro k
    unfold repetition
    exact div_nonneg (tsum_nonneg (fun _ => by positivity)) (by positivity)
  · intro k
    have a := hasSum_le (geometric_bound h p q k) (inner k) (base.mul_right (x^k))
    rw [div_le_iff₀ (by positivity : 0 < (k:ℝ)+2)]
    exact a.trans (by nlinarith [pow_nonneg p k, mul_nonneg (pow_nonneg p k) (Nat.cast_nonneg (α := ℝ) k)])

end KimPark.Sharp
