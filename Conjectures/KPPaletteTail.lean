import Conjectures.KPBlockTail

/-! Uniform approximation for arbitrary palettes, including evaluations
close to zero in the marking variable. -/
noncomputable section
namespace KimPark.Sharp.Cert
open Real Finset Set
set_option maxHeartbeats 2300000


def rb (m : ℕ) (s y : ℝ) (j : ℕ) := (block m s y j).re
def rf (m : ℕ) (s y : ℝ) (i : ℕ) := (factor m s y i).re

lemma rf_zero (m : ℕ) (s y : ℝ) : rf m s y 0 = exp y := by
  simp [rf,factor,← Complex.ofReal_exp]

lemma rf_step (m : ℕ) (s y : ℝ) (k : ℕ) :
    rf m s y (k+1) = 1 + repetition (fun j => F m (j+1)) s k := by
  have e : repeatAt (fun j => F m (j+1)) k s =
      ↑(repetition (fun j => F m (j+1)) s k) := by
    simp [repeatAt,repetition,sectorTerm,Complex.ofReal_tsum]
  simp [rf,factor,smallForest,e]

lemma rf_bound (m : ℕ) {s y : ℝ} (p : 0 ≤ s) (q : s ≤ 0.25) (l : exp y ≤ 2) (i : ℕ) :
    |rf m s y i - 1| ≤ (1/4:ℝ)^i := by
  cases i with
  | zero => rw [rf_zero,pow_zero,abs_le]; constructor <;> linarith [exp_pos y]
  | succ k =>
    rw [rf_step,add_sub_cancel_left,abs_of_nonneg (tsum_nonneg fun _ => by positivity)]
    have r := repeat_inner (b := fun j => F m (j+1)) (fun j => forest_majorant m (j+1)) p q k
    apply le_of_tendsto r.tendsto_sum_nat
    refine Filter.Eventually.of_forall fun n => ?_
    have h := partial_bound n
    rw [sum_range_succ',show wf 0 = 1 by simp [wf,forest_start]] at h
    have cap (j : ℕ) : (F m (j+1):ℝ)*(s^(j+1))^(k+2) ≤ wf (j+1)*(1/2)*(1/4)^k := by
      have a : F m (j+1) ≤ forest (j+1) :=
        (mono (Nat.le_max_left m (j+1)) (j+1)).1.trans_eq
          (diagonal _ _ (Nat.le_max_right m (j+1))).1
      have u : 8*s^2 ≤ 1/2 := by nlinarith
      have v : (8*s^2)^(j+1) ≤ 1/2 :=
        (pow_le_of_le_one (by positivity) (by linarith) (by omega)).trans u
      have t : s^((j+1)*k) ≤ (1/4:ℝ)^k :=
        (pow_le_pow_of_le_one p (by linarith) (by nlinarith : k ≤ (j+1)*k)).trans
          (pow_le_pow_left₀ p (by linarith) k)
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left v (show 0 ≤ wf (j+1) by
        unfold wf; positivity)) t (by positivity) (by unfold wf; positivity)
      refine le_trans (mul_le_mul_of_nonneg_right
        (show (F m (j+1):ℝ) ≤ forest (j+1) by exact_mod_cast a) (by positivity)) ?_
      apply le_trans _ hh
      rw [wf,mul_pow,← pow_mul,← pow_mul,
        ← mul_assoc ((forest (j+1):ℝ) / _) ((8:ℝ)^(j+1)),div_mul_cancel₀ _ (by positivity)]
      rw [mul_assoc,← pow_add]
      exact le_of_eq (by rw [show (j+1)*(k+2) = 2*(j+1)+(j+1)*k by ring])
    refine (sum_le_sum (s := range n) (fun j _ => cap j)).trans ?_
    rw [← sum_mul,← sum_mul,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (show (∑ i ∈ range n, wf (i+1)) ≤ 0.5 by linarith)
      (show 0 ≤ (1/4:ℝ)^k by positivity)]

lemma block_tail (m : ℕ) {s y : ℝ} (p : 0 ≤ s) (q : s ≤ 0.25) (l : exp y ≤ 2)
    (n j : ℕ) (le : n ≤ j) :
    |rb m s y j - rb m s y n| ≤ 8*(1/2:ℝ)^n := by
  have key := delta_cap (rb m s y) (rf m s y) (by simp [rb,block])
    (real_block_rec m s y) (rf_bound m p q l)
  have bd (k : ℕ) : |rb m s y (n+k) - rb m s y n| ≤
      8*(1/2:ℝ)^n - 8*(1/2:ℝ)^(n+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have t := key (n+k+1)
      rw [delta,pow_succ] at t
      rw [← Nat.add_assoc,pow_succ]
      exact (abs_sub_le _ (rb m s y (n+k)) _).trans (by linarith)
  have t := bd (j-n)
  rw [Nat.add_sub_of_le le] at t
  exact t.trans (sub_le_self _ (by positivity))

end KimPark.Sharp.Cert
