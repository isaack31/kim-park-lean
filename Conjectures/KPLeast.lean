import Conjectures.KPStable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A coefficient proof of the obstruction to every smaller constant.
No singular expansion, divergence of F' or derivative limit is required. -/
noncomputable section
namespace KimPark.Sharp
open Finset Filter Topology KPFinite
set_option maxHeartbeats 900000

private lemma first_le (v : ℕ → ℕ) {n : ℕ} (h : 1 ≤ n) : v 1 ≤ evalSum v n := by
  induction n,h using Nat.le_induction with
  | base => simp [evalSum]
  | succ n _ ih => rw [evalSum]; exact ih.trans (Nat.le_add_right ..)

/-- The i=k=1 term adds one isolated vertex. -/
theorem forest_pos (m n : ℕ) : 0 < F m n := by
  induction n with
  | zero => simpa only [F, Species.f0] using Nat.one_pos
  | succ n ih =>
    unfold F at *
    apply Nat.pos_of_mul_pos_left (a := n+1)
    rw [Species.weightF, msetTerm]
    refine lt_of_lt_of_le ?_ (first_le _ (Nat.succ_pos n))
    refine lt_of_lt_of_le ?_ (first_le _ (by simp))
    simpa [KPLower.Z, Species.b0] using ih

theorem convolution_le (n : ℕ) :
    ∑ i ∈ range (n+1), i * forest i * groups (n-i) ≤ n * groups n := by
  rw [groups_eq]
  let g (i : ℕ) := i * forest i * groups (n-i)
  change ∑ i ∈ range (n+1), g i ≤ _
  rw [Counts.sum_shift, show g 0 = 0 by simp [g], zero_add]
  unfold msetTerm
  suffices ∀ k, k ≤ n → evalSum g k ≤ evalSum (fun i =>
      evalSum (fun a => i * forest i * groups (n-i*a)) (n/i)) k from this n le_rfl
  intro k hk
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [evalSum,evalSum]
    apply Nat.add_le_add (ih (by omega))
    simpa only [g, mul_one] using first_le
      (fun a => (k+1) * forest (k+1) * groups (n-(k+1)*a))
      (show 1 ≤ n/(k+1) from (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hk))

theorem forest_le (n : ℕ) : forest n ≤ groups n := by
  by_cases z : n = 0
  · subst n
    exact le_of_eq ((canonical 0).f0.trans ((canonical 0).b0 0).symm)
  have h := convolution_le n
  rw [sum_range_succ, Nat.sub_self, show groups 0 = 1 from (canonical 0).b0 0, mul_one] at h
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans h) (by omega)

def mass (ρ : ℝ) (i : ℕ) := (groups i : ℝ)*ρ^i
def pointed (ρ : ℝ) (i : ℕ) := (i:ℝ)*forest i*ρ^i

theorem conv_scaled {ρ : ℝ} (p : 0 ≤ ρ) (n : ℕ) :
    ∑ i ∈ range (n+1), pointed ρ i * mass ρ (n-i) ≤ (n:ℝ)*groups n*ρ^n := by
  have t : (∑ i ∈ range (n+1), (i:ℝ)*forest i*groups (n-i)) ≤ (n:ℝ)*groups n := by
    exact_mod_cast convolution_le n
  refine le_trans ?_ (mul_le_mul_of_nonneg_right t (pow_nonneg p n))
  rw [sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  have l : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  unfold pointed mass
  calc
    _ = (i:ℝ)*forest i*groups (n-i)*(ρ^i*ρ^(n-i)) := by ring
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le l]

theorem abel_bound {ρ t c : ℝ} (p : 0 < ρ) (pt : 0 < t) (ht : t < 1)
    (sm : Summable (mass ρ)) (h : ∀ j, (groups j : ℝ) ≤ c*forest j) :
    (∑' j, mass (ρ*t) j) ≤ c := by
  have nn (j) : 0 ≤ mass ρ j := by unfold mass; positivity
  have sub : Summable (mass (ρ*t)) := by
    refine Summable.of_nonneg_of_le (fun i => by unfold mass; positivity) ?_ sm
    intro i
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right p.le ht.le) _) (by positivity)
  have weighted : Summable (pointed (ρ*t)) := by
    have geom := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖t‖ < 1 by simpa [Real.norm_eq_abs,abs_of_pos pt])
    refine Summable.of_nonneg_of_le (fun i => by unfold pointed; positivity) ?_
      (geom.mul_right (∑' j, mass ρ j))
    intro i
    have t1 : (forest i : ℝ)*ρ^i ≤ ∑' j, mass ρ j :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast forest_le i) (pow_nonneg p.le i)).trans
        (sm.le_tsum i (fun j _ => nn j))
    rw [pow_one]
    convert mul_le_mul_of_nonneg_left t1 (show 0 ≤ (i:ℝ)*t^i by positivity) using 1
    unfold pointed
    rw [mul_pow]
    ring
  have cv := hasSum_sum_range_mul_of_summable_norm (f := pointed (ρ*t)) (g := mass (ρ*t))
    (by simpa only [Real.norm_eq_abs] using weighted.abs)
    (by simpa only [Real.norm_eq_abs] using sub.abs)
  have tot := hasSum_le (fun n => (conv_scaled (mul_pos p pt).le n).trans
    (show (n:ℝ)*groups n*(ρ*t)^n ≤ pointed (ρ*t) n * c from by
      unfold pointed
      convert mul_le_mul_of_nonneg_left (h n) (show 0 ≤ (n:ℝ)*(ρ*t)^n by positivity)
        using 1 <;> ring)) cv (weighted.hasSum.mul_right c)
  have hp : (0:ℝ) < forest 1 := by exact_mod_cast forest_pos 1 1
  have pos : 0 < ∑' j, pointed (ρ*t) j := by
    apply lt_of_lt_of_le _ (weighted.le_tsum 1 (fun j _ => by unfold pointed; positivity))
    unfold pointed
    positivity
  exact le_of_mul_le_mul_left tot pos

/-- At every positive point of convergence, the unrestricted group series
is a lower bound for any proposed uniform bound on the finite ratios. -/
theorem obstruction {ρ c : ℝ} (p : 0 < ρ) (sm : Summable (mass ρ))
    (h : ∀ j, (groups j : ℝ) ≤ c*forest j) : (∑' j, mass ρ j) ≤ c := by
  apply le_of_tendsto sm.hasSum
  filter_upwards with s
  have cont : Continuous (fun t : ℝ => ∑ j ∈ s, mass (ρ*t) j) := by
    unfold mass
    fun_prop
  have lim := cont.continuousWithinAt (x := 1) (s := Set.Iio 1)
  simp only [ContinuousWithinAt,mul_one] at lim
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
  have pt := ht.1
  have sub : Summable (mass (ρ*t)) := by
    refine Summable.of_nonneg_of_le (fun i => by unfold mass; positivity) ?_ sm
    intro i
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right p.le ht.2.le) _) (by positivity)
  exact (sub.sum_le_tsum s (fun j _ => by unfold mass; positivity)).trans
    (abel_bound p pt ht.2 sm h)
end KimPark.Sharp
