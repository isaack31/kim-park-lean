import Conjectures.KPNewtonRows
import Conjectures.KPForestMass
import Conjectures.KPTreeMass

/-! The exponential formula for multisets. The upper bound for a finite
truncation does not assume convergence of either singleton series. -/
noncomputable section
namespace KimPark.Sharp
open Finset Real KPLower Inventory
set_option maxHeartbeats 1300000

variable {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25)
include p q

lemma EulerLaw.cut {v b : ℕ → ℕ} (h : EulerLaw v b) (cap : ∀ i, v i ≤ 8^(i+1)) (N : ℕ) :
    cutAt b x N ≤ exp (cutAt (Z v) x N + cycleSum v x) := by
  let t := cutAt (Z v) x N
  let a := treeWeights v x t
  have cmp (i : ℕ) : cutAt (Z v) (x^(i+1)) N ≤ a i := by
    cases i with
    | zero => simp [a,treeWeights,t]
    | succ k =>
      have s := repeat_sum cap p q k
      exact (cut_le (by positivity) s.summable N).trans_eq s.tsum_eq
  have f := cut_parts v x N
  rw [h.identify,← f.tsum_eq,← weights_primitive cap p q]
  refine newton_upper (weights_sum cap p q t) f.summable
    (fun j => cut_nn (L v j) p N) (unit_cut (emptyL v) x N) ?_
  intro n
  exact (group_cut (groupL v) p N n).trans (sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_right (cmp i) (cut_nn _ p _)))

theorem EulerLaw.value {v b : ℕ → ℕ} (h : EulerLaw v b) (cap : ∀ i, v i ≤ 8^(i+1))
    (sv : Summable (row (Z v) x)) (sb : Summable (row b x)) :
    valAt b x = exp (valAt (Z v) x + cycleSum v x) := by
  let t := valAt (Z v) x
  have w (i : ℕ) : HasSum (row (Z v) (x^(i+1))) (treeWeights v x t i) := by
    cases i with
    | zero => rw [pow_one]; exact sv.hasSum
    | succ k => exact repeat_sum cap p q k
  rw [h.identify] at sb ⊢
  obtain ⟨sg,f⟩ := value_parts v p sb
  rw [← f.tsum_eq,← weights_primitive cap p q]
  refine newton_exact (weights_sum cap p q t) f.summable (unit_value (emptyL v) x) ?_
  intro n
  have e : (fun i : ℕ => valAt (Z v) (x^(i+1))) = treeWeights v x t :=
    funext fun i => (w i).tsum_eq
  rw [← e]
  exact group_value (groupL v) p (fun i => (w i).summable) n (fun i _ => sg i)

omit p q in
lemma finite_law (m : ℕ) : EulerLaw (B m m) (F m) :=
  ⟨(canonical m).f0,(canonical m).weightF⟩

omit p q in
private lemma capB (m j : ℕ) : B m m j ≤ 8^(j+1) :=
  (finite_le_diag m j).trans ((groups_le_next j).trans (majorant _))

lemma multiset_cut (m N : ℕ) :
    cutAt (F m) x N ≤ exp (cutAt (canonical m).T x N + cycleSum (B m m) x) := by
  rw [Species.tree]
  exact (finite_law m).cut p q (capB m) N

theorem multiset_value {m : ℕ} (sf : Summable (row (F m) x)) :
    valAt (F m) x = exp (valAt (canonical m).T x + cycleSum (B m m) x) := by
  have st := trees_summable p sf
  rw [Species.tree] at st ⊢
  exact (finite_law m).value p q (capB m) st sf

end KimPark.Sharp
