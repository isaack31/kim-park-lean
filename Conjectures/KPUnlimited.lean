import Conjectures.KPMultisetValue

/-! The two unrestricted multiset equations, including convergence at
a solution of the scalar characteristic equations. Only repeated terms
enter those equations. -/
noncomputable section
namespace KimPark.Sharp
open Real KPLower KPFinite Finset Filter
set_option maxHeartbeats 1500000

lemma forest_start : forest 0 = 1 := (canonical 0).f0

lemma forest_law : EulerLaw groups forest := by
  refine ⟨forest_start,fun n => ?_⟩
  rw [forest_eq]
  apply Decode.sum_eq
  intro i hi _
  cases i with
  | zero => omega
  | succ i => rfl

lemma groups_law : EulerLaw (KPLower.tail forest) groups := by
  refine ⟨(canonical 0).b0 0,fun n => ?_⟩
  rw [groups_eq]
  apply Decode.sum_eq
  intro i hi _
  cases i with
  | zero => omega
  | succ i => rfl

lemma group_cap (j : ℕ) : groups j ≤ 8^(j+1) :=
  (groups_le_next j).trans (majorant _)

lemma tail_cap (j : ℕ) : KPLower.tail forest j ≤ 8^(j+1) := majorant _

lemma nonempty_cut (x : ℝ) (N : ℕ) :
    cutAt (Z (KPLower.tail forest)) x N = cutAt forest x N - 1 := by
  simp only [cutAt,sum_range_succ',row,Z,KPLower.tail,forest_start,Nat.cast_one,
    Nat.cast_zero,pow_zero,zero_mul,one_mul,add_zero,add_sub_cancel_right]

lemma nonempty_value {x : ℝ} (s : Summable (row forest x)) :
    HasSum (row (Z (KPLower.tail forest)) x) (valAt forest x - 1) := by
  apply (hasSum_nat_add_iff' 1).mp
  have t := (hasSum_nat_add_iff' 1).mpr s.hasSum
  change HasSum _ (valAt forest x - _) at t
  simpa only [sum_range_one,row,Z,KPLower.tail,forest_start,Nat.cast_one,Nat.cast_zero,
    pow_zero,zero_mul,one_mul,sub_zero] using t

structure ScalarCritical (ρ ξ : ℝ) : Prop where
  trees : cycleSum groups ρ = ξ - exp (-ξ)
  sets : ρ * exp (exp ξ - 1 + cycleSum (KPLower.tail forest) ρ) = exp (-ξ)

namespace ScalarCritical
variable {ρ ξ : ℝ} (d : ScalarCritical ρ ξ) (p : 0 ≤ ρ) (q : ρ ≤ 0.25)
include d p q

lemma partial_bounds (l : 0 ≤ ξ) (N : ℕ) :
    cutAt forest ρ N ≤ exp ξ ∧
    cutAt groups ρ N ≤ exp (exp ξ - 1 + cycleSum (KPLower.tail forest) ρ) := by
  suffices h : cutAt forest ρ N ≤ exp ξ by
    refine ⟨h,(groups_law.cut p q tail_cap N).trans (exp_le_exp.mpr ?_)⟩
    rw [nonempty_cut]
    linarith
  induction N with
  | zero => simpa [cutAt,row,forest_start] using one_le_exp l
  | succ N ih =>
    have g := groups_law.cut p q tail_cap N
    rw [nonempty_cut] at g
    have le : ρ * cutAt groups ρ N ≤ exp (-ξ) := by
      rw [← d.sets]
      exact mul_le_mul_of_nonneg_left (g.trans (exp_le_exp.mpr (by linarith))) p
    refine (forest_law.cut p q group_cap (N+1)).trans (exp_le_exp.mpr ?_)
    rw [tree_cut,d.trees]
    linarith

omit d p q in
private lemma tangent {f t a : ℝ}
    (h : f = exp a * exp (t - exp (-a)))
    (e : t = exp (-a) * exp (f - exp a)) : t = exp (-a) := by
  by_contra ne
  have u := mul_lt_mul_of_pos_left (add_one_lt_exp (sub_ne_zero.mpr ne)) (exp_pos a)
  have v := mul_le_mul_of_nonneg_left (add_one_le_exp (f - exp a)) (exp_pos (-a)).le
  rw [← h] at u
  rw [← e] at v
  have w := mul_lt_mul_of_pos_left u (exp_pos (-a))
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul] at w
  have c : exp (-a) * exp a = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  linarith

theorem tree_sum (l : 0 ≤ ξ) :
    HasSum (fun j : ℕ => (groups j:ℝ)*ρ^(j+1)) (exp (-ξ)) := by
  have sf := sum_of_cuts p (fun n => (d.partial_bounds p q l n).1)
  have sg := sum_of_cuts p (fun n => (d.partial_bounds p q l n).2)
  have st : Summable (row (Z groups) ρ) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [row,Z,pow_succ,← mul_assoc] using sg.mul_right ρ
  have sn := nonempty_value sf
  have f := forest_law.value p q group_cap st sf
  have g := groups_law.value p q tail_cap sn.summable sg
  rw [tree_value sg,d.trees] at f
  rw [show valAt (Z (KPLower.tail forest)) ρ = _ from sn.tsum_eq] at g
  have same : ρ * valAt groups ρ = exp (-ξ) := by
    apply tangent (f := valAt forest ρ)
    · rw [← exp_add,f]
      congr 1
      ring
    · conv_rhs => lhs; rw [← d.sets]
      rw [mul_assoc,← exp_add,g]
      congr 2
      ring
  rw [← same]
  apply (sg.hasSum.mul_left ρ).congr_fun
  intro j
  rw [row,pow_succ]
  ring

end ScalarCritical
end KimPark.Sharp
