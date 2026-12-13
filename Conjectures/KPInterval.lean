import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Rational certification of the last numerical conversion in Section 6. -/
namespace KimPark.Sharp
open Real
set_option maxHeartbeats 1500000

structure Bracket (ρ ξ : ℝ) : Prop where
  left : 0.23868564645 < ρ
  right : ρ < 0.23868564646
  lo : 0.59023745427 < ξ
  hi : ξ < 0.59023745430

theorem Bracket.interval {ρ ξ : ℝ} (h : Bracket ρ ξ) :
    2.3218642644 < 1 / (ρ * exp ξ) ∧ 1 / (ρ * exp ξ) < 2.3218642648 := by
  have p : 0 < ρ := by linarith [h.left]
  have lower := (abs_le.mp (Real.exp_bound (x := 0.59023745427)
    (by norm_num) (n := 15) (by decide))).1
  have upper := (abs_le.mp (Real.exp_bound (x := 0.59023745430)
    (by norm_num) (n := 15) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at lower upper
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    have t := mul_le_mul h.right.le (exp_le_exp.mpr h.hi.le) (exp_pos ξ).le (by norm_num)
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    have t := mul_le_mul h.left.le (exp_le_exp.mpr h.lo.le) (exp_pos _).le p.le
    linarith
end KimPark.Sharp
