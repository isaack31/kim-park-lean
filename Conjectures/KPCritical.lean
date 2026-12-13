import Conjectures.KPStable
import Conjectures.KPJump
import Mathlib.Analysis.SpecificLimits.Basic

/-! Control of the lost repetition terms. All counts here are those of
the original quotients or their stabilized diagonal. No asymptotics used. -/
noncomputable section
namespace KimPark.Sharp
open Real
set_option maxHeartbeats 800000

/-- U(x) = sum over k≥2 of T(x^k)/k. C records the inner tree sums. -/
structure CyclesAt (b : ℕ → ℕ) (x U : ℝ) where
  C : ℕ → ℝ
  inner : ∀ k : ℕ, HasSum (fun j : ℕ => (b j : ℝ) * (x^(j+1))^(k+2)) (C k)
  outer : HasSum (fun k : ℕ => C k / (k+2:ℝ)) U

theorem cycle_loss {m : ℕ} {ρ r U V τ : ℝ} (p : 0 < ρ) (q : ρ ≤ 0.25)
    (pr : ρ ≤ r) (ht : τ ≤ 1) (tree : HasSum (fun j : ℕ => (groups j : ℝ)*ρ^(j+1)) τ)
    (small : CyclesAt (B m m) r U) (large : CyclesAt groups ρ V) :
    V-U < r^(m+1) := by
  have one : ρ ≤ 1 := by linarith
  have back (k : ℕ) : large.C k - small.C k ≤ τ*(ρ^(m+2)*ρ^k) := by
    refine hasSum_le ?_ ((large.inner k).sub (small.inner k)) (tree.mul_right _)
    intro j
    by_cases hj : j ≤ m
    · rw [(diagonal m j hj).2]
      have h := pow_le_pow_left₀ (pow_nonneg p.le (j+1))
        (pow_le_pow_left₀ p.le pr (j+1)) (k+2)
      exact le_trans (sub_nonpos.mpr (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))
        (by positivity)
    · apply le_trans (sub_le_self _ (by have := p.trans_le pr; positivity))
      rw [mul_assoc, ← pow_add, ← pow_add, ← pow_mul]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply pow_le_pow_of_le_one p.le one
      nlinarith
  have gm := (hasSum_geometric_of_lt_one p.le (by linarith : ρ < 1)).mul_left (ρ^(m+2))
  have gap : V-U ≤ ρ^(m+2)*(1-ρ)⁻¹ := by
    refine hasSum_le ?_ (large.outer.sub small.outer) gm
    intro k
    simp only [← sub_div]
    rw [div_le_iff₀ (by positivity : 0 < (k:ℝ)+2)]
    refine (back k).trans ?_
    rw [mul_comm τ]
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have fine : ρ^(m+2)*(1-ρ)⁻¹ < ρ^(m+1) := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith : 0 < 1-ρ), pow_succ ρ (m+1)]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  exact (gap.trans_lt fine).trans_le (pow_le_pow_left₀ p.le pr _)

end KimPark.Sharp
