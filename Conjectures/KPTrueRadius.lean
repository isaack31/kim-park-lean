import Conjectures.KPCriticalLower

/-! Identify the positive endpoint of convergence for the unrestricted
forest series. Both tangent inequalities hold at a putative larger
argument, and the extra root factor makes the second one strict. -/
noncomputable section
namespace KimPark.Sharp
open Real KPLower
set_option maxHeartbeats 1300000

lemma row_down {v : ℕ → ℕ} {x y : ℝ} (p : 0 ≤ x) (le : x ≤ y)
    (s : Summable (row v y)) : Summable (row v x) := by
  refine Summable.of_nonneg_of_le (row_nn v p) ?_ s
  intro i
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p le i) (Nat.cast_nonneg _)

namespace ScalarCritical
variable {ρ ξ : ℝ} (d : ScalarCritical ρ ξ) (b : Bracket ρ ξ)
include d b

lemma forest_sum : HasSum (row forest ρ) (exp ξ) := by
  have p : 0 ≤ ρ := by linarith [b.left]
  have q : ρ ≤ 0.25 := by linarith [b.right]
  have l : 0 ≤ ξ := by linarith [b.lo]
  have s := sum_of_cuts p (fun n => (d.partial_bounds p q l n).1)
  have st : HasSum (row (Z groups) ρ) (exp (-ξ)) := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa only [Finset.sum_range_one,row,Z,Nat.cast_zero,zero_mul,sub_zero] using d.tree_sum p q l
  have e := forest_law.value p q group_cap st.summable s
  rw [show valAt (Z groups) ρ = _ from st.tsum_eq,d.trees,add_sub_cancel] at e
  exact s.hasSum_iff.mpr e

private lemma no_larger {x : ℝ} (le : ρ < x) (q : x ≤ 0.25)
    (sf : Summable (row forest x)) : False := by
  have p : 0 ≤ ρ := by linarith [b.left]
  have px := p.trans le.le
  have st : Summable (row (Z groups) x) := by
    refine Summable.of_nonneg_of_le (row_nn _ px) ?_ sf
    intro i
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    cases i with
    | zero => simp [Z]
    | succ i => exact_mod_cast groups_le_next i
  have sg : Summable (row groups x) := by
    have pos := p.trans_lt le
    simpa only [row,Z,pow_succ,← mul_assoc,mul_div_cancel_right₀ _ pos.ne'] using
      ((summable_nat_add_iff 1).mpr st).div_const x
  have sn := nonempty_value sf
  have f := forest_law.value px q group_cap st sf
  have g := groups_law.value px q tail_cap sn.summable sg
  rw [tree_value sg] at f
  rw [show valAt (Z (KPLower.tail forest)) x = _ from sn.tsum_eq] at g
  have u := Grid.cycle_mono group_cap ⟨p,le.le.trans q⟩ ⟨px,q⟩ le.le
  have v := Grid.cycle_mono tail_cap ⟨p,le.le.trans q⟩ ⟨px,q⟩ le.le
  rw [d.trees] at u
  have first : exp ξ * exp (x * valAt groups x - exp (-ξ)) ≤ valAt forest x := by
    rw [← exp_add,f,exp_le_exp]
    linarith
  have second : exp (-ξ) * exp (valAt forest x - exp ξ) < x * valAt groups x := by
    rw [← d.sets,mul_assoc,← exp_add,g]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos le
      (exp_le_exp.mpr (by linarith)) p (exp_pos _)
  have w := mul_le_mul_of_nonneg_left first (exp_pos (-ξ)).le
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul] at w
  have e := mul_le_mul_of_nonneg_left (add_one_le_exp (valAt forest x - exp ξ)) (exp_pos (-ξ)).le
  have c : exp (-ξ) * exp ξ = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  linarith [add_one_le_exp (x * valAt groups x - exp (-ξ))]

theorem convergence {x : ℝ} (p : 0 ≤ x) : Summable (row forest x) ↔ x ≤ ρ := by
  refine ⟨fun s => ?_,fun le => row_down p le (d.forest_sum b).summable⟩
  by_contra! h
  have lt : ρ < min x 0.25 := lt_min h (by linarith [b.right])
  exact d.no_larger b lt (min_le_right _ _) (row_down (le_min p (by norm_num)) (min_le_left _ _) s)

end ScalarCritical

theorem lower_at_radius :
    ∃ ρ ξ : ℝ, Bracket ρ ξ ∧ UnrestrictedPoint ρ ξ ∧
      HasSum (row forest ρ) (exp ξ) ∧
      (∀ x : ℝ, 0 ≤ x → (Summable (row forest x) ↔ x ≤ ρ)) ∧
      ∀ c ∈ upperBounds ratios, 1/(ρ*exp ξ) ≤ c := by
  obtain ⟨ρ,ξ,b,d⟩ := certified_point
  have u : UnrestrictedPoint ρ ξ := ⟨d.tree_sum (by linarith [b.left])
    (by linarith [b.right]) (by linarith [b.lo]),d.trees⟩
  exact ⟨ρ,ξ,b,u,d.forest_sum b,fun _ => d.convergence b,
    fun _ h => least_of_point (by linarith [b.left]) u h⟩

end KimPark.Sharp
