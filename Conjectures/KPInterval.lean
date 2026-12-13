import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Rational certification of the last numerical conversion in Section 6. -/
namespace KimPark.Sharp
open Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

structure Bracket (ρ ξ : ℝ) : Prop where
  left : 0.23868564645 < ρ
  right : ρ < 0.23868564646
  lo : 0.59023745427 < ξ
  hi : ξ < 0.59023745430

namespace Grid
open Finset

def taylor (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => taylor x n + x^n / n.factorial

def error (x : ℚ) := |x|^17 * (18 / ((Nat.factorial 17 : ℚ)*17))

lemma exp_bounds (x : ℚ) (small : |x| ≤ 1) :
    ↑(taylor x 17 - error x) ≤ exp (x:ℝ) ∧ exp (x:ℝ) ≤ ↑(taylor x 17 + error x) := by
  have sum (n : ℕ) : (taylor x n : ℝ) = ∑ i ∈ range n, (x:ℝ)^i / i.factorial := by
    induction n with
    | zero => simp [taylor]
    | succ n ih => simp [taylor, Finset.sum_range_succ, ih]
  have h := abs_le.mp (Real.exp_bound (x := (x:ℝ)) (by exact_mod_cast small)
    (n := 17) (by decide))
  rw [← sum] at h
  have e : (error x : ℝ) = |(x:ℝ)|^17 * (((17:ℕ).succ : ℝ) / ((Nat.factorial 17 : ℝ)*17)) := by
    unfold error
    push_cast
    ring
  rw [Rat.cast_add, Rat.cast_sub, e]
  constructor <;> linarith only [h.1,h.2]

lemma exp_lo (x l : ℚ) (s : |x| ≤ 1) (h : l ≤ taylor x 17 - error x) :
    (l:ℝ) ≤ exp (x:ℝ) :=
  (Rat.cast_le.mpr h).trans (exp_bounds x s).1

lemma exp_hi (x u : ℚ) (s : |x| ≤ 1) (h : taylor x 17 + error x ≤ u) :
    exp (x:ℝ) ≤ (u:ℝ) :=
  (exp_bounds x s).2.trans (Rat.cast_le.mpr h)

end Grid

theorem Bracket.interval {ρ ξ : ℝ} (h : Bracket ρ ξ) :
    2.3218642644 < 1 / (ρ * exp ξ) ∧ 1 / (ρ * exp ξ) < 2.3218642648 := by
  have p : 0 < ρ := by linarith [h.left]
  have lower : 1.80441683101 ≤ exp 0.59023745427 := by
    simpa using Grid.exp_lo 0.59023745427 1.80441683101 (by decide +kernel) (by decide +kernel)
  have upper : exp 0.59023745430 ≤ 1.80441683107 := by
    simpa using Grid.exp_hi 0.59023745430 1.80441683107 (by decide +kernel) (by decide +kernel)
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    have t := mul_le_mul h.right.le (exp_le_exp.mpr h.hi.le) (exp_pos ξ).le (by norm_num)
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    have t := mul_le_mul h.left.le (exp_le_exp.mpr h.lo.le) (exp_pos _).le p.le
    linarith
end KimPark.Sharp
