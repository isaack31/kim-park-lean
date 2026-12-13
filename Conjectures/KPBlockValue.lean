import Conjectures.KPBlockGap
import Conjectures.KPForestMass
import Conjectures.KPNewtonRows
import Conjectures.KPTreeMass

/-! The finite colour-group polynomial at a real argument. Its singleton
input can be a bound for a cutoff or the exact mass. -/
noncomputable section
namespace KimPark.Sharp
open Real Finset
open scoped ComplexConjugate
set_option maxHeartbeats 1300000

lemma block_is_real (m : ℕ) (x y : ℝ) (j : ℕ) :
    block m x y j = ↑(block m x y j).re := by
  have e := block_conj m x y j
  rw [Complex.conj_ofReal,Complex.conj_ofReal] at e
  have t := congrArg Complex.im e
  rw [Complex.conj_im] at t
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

lemma block_row_sum {m j : ℕ} {x : ℝ} (p : 0 ≤ x) (sf : Summable (row (F m) x))
    (hj : j ≤ m) : Summable (row (B m j) x) := by
  have s := (summable_nat_add_iff 1).mpr sf
  by_cases z : x = 0
  · subst x
    apply (summable_nat_add_iff 1).mp
    simpa [row] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
  refine (summable_mul_left_iff z).mp ?_
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg p (row_nn _ p i)) ?_ s
  intro i
  have lt : B m j i ≤ F m (i+1) := ((canonical m).mono j m hj i).trans
    ((canonical m).T_le_F (i+1))
  simp only [row,pow_succ]
  rw [mul_left_comm, mul_comm x]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast lt) (by positivity)

variable {m : ℕ} {x y : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25)
include p q

lemma small_group_sum (m : ℕ) (y : ℝ) (k : ℕ) :
    HasSum (row (F m) (x^(k+2))) (factor m x y (k+1)).re := by
  have sm := small_row_sum (forest_majorant m) p q k
  have e : factor m x y (k+1) = ↑(valAt (F m) (x^(k+2))) := by
    rw [valAt,sm.tsum_eq_zero_add]
    simp only [factor,smallForest,repeatAt,sectorTerm,row,show F m 0 = 1 from (canonical m).f0,
      pow_zero,Nat.cast_one,mul_one,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_tsum]
    congr 1
    apply tsum_congr
    intro j
    push_cast
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [e,Complex.ofReal_re]
  exact sm.hasSum

theorem block_cut {N : ℕ} (h : cutAt (F m) x N ≤ exp y) (j : ℕ) :
    cutAt (B m j) x N ≤ (block m x y j).re := by
  have cap (i : ℕ) : cutAt (F m) (x^(i+1)) N ≤ (factor m x y i).re := by
    cases i with
    | zero => simpa [factor,← Complex.ofReal_exp] using h
    | succ k =>
      have s := small_group_sum p q m y k
      exact (cut_le (by positivity) s.summable N).trans_eq s.tsum_eq
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [B,unit_cut (canonical m).emptyB x N,block]
    | succ j =>
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(j+1:ℕ) by positivity)
      rw [real_block_rec,Nat.add_sub_cancel,Nat.cast_succ]
      refine (group_cut (canonical m).groupB p N j).trans ?_
      apply sum_le_sum
      intro i _
      exact mul_le_mul (cap i) (ih (j-i) (by omega)) (cut_nn _ p _)
        ((cut_nn _ (by positivity) _).trans (cap i))

theorem block_value (sf : Summable (row (F m) x)) (h : valAt (F m) x = exp y)
    (j : ℕ) (hj : j ≤ m) : valAt (B m j) x = (block m x y j).re := by
  have eq (i : ℕ) : HasSum (row (F m) (x^(i+1))) (factor m x y i).re := by
    cases i with
    | zero =>
      rw [pow_one,factor,← Complex.ofReal_exp,Complex.ofReal_re,← h]
      exact sf.hasSum
    | succ k => exact small_group_sum p q m y k
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [B,unit_value (canonical m).emptyB x,block]
    | succ j =>
      apply mul_left_cancel₀ (show (↑(j+1:ℕ):ℝ) ≠ 0 by positivity)
      rw [real_block_rec,Nat.add_sub_cancel,Nat.cast_succ]
      refine (group_value (canonical m).groupB p (fun i => (eq i).summable) j
        (fun i hi => block_row_sum p sf (hi.trans hj))).trans ?_
      exact sum_congr rfl fun i _ => congrArg₂ (· * ·) (eq i).tsum_eq
        (ih (j-i) (by omega) (by omega))

end KimPark.Sharp
