import Conjectures.KPCharacteristic

/-! No assumption about ordering the critical radii. If the finite radius
were smaller, both T and U would be smaller there. The singleton correction
instead makes T strictly too large. -/
noncomputable section
namespace KimPark.Sharp.RealData
open Real

variable {m : ℕ} {r η : ℝ} (d : RealData m r η)
include d

lemma tree_value : HasSum (fun j : ℕ => (B m m j:ℝ)*r^(j+1))
    (η - cycleSum (B m m) r) := by
  have t := d.series.circle.treeSum (w := 0) rfl
  have h := d.germ_eq
  simp only [germ,point,Complex.exp_zero,mul_one,U_real] at h t
  apply Complex.hasSum_ofReal.mp
  rw [Complex.ofReal_sub,← eq_sub_of_add_eq h]
  simpa only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow] using t

theorem radius_gt (hm : 1 ≤ m) {ρ ξ : ℝ} (q : ρ ≤ 0.25)
    (trees : HasSum (fun j : ℕ => (groups j:ℝ)*ρ^(j+1)) (exp (-ξ)))
    (crit : cycleSum groups ρ = ξ-exp (-ξ)) : ρ < r := by
  by_contra! h
  have p := d.series.positive
  have pr := p.trans_le h
  have ht : η-cycleSum (B m m) r ≤ exp (-ξ) := by
    refine hasSum_le ?_ d.tree_value trees
    intro j
    exact mul_le_mul (by exact_mod_cast finite_le_diag m j) (pow_le_pow_left₀ p.le h _)
      (by positivity) (by positivity)
  let s := cycles (finite_le_diag m) p.le d.series.small
  let l := cycles (b := groups) (fun _ => le_rfl) pr.le q
  have hu : cycleSum (B m m) r ≤ cycleSum groups ρ := by
    refine hasSum_le ?_ s.outer l.outer
    intro k
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine hasSum_le ?_ (s.inner k) (l.inner k)
    intro j
    exact mul_le_mul (by exact_mod_cast finite_le_diag m j)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ p.le h _) _) (by positivity) (by positivity)
  have he : η ≤ ξ := by linarith
  linarith [exp_le_exp.mpr (neg_le_neg he), d.correction hm, pow_pos p (m+1)]

end KimPark.Sharp.RealData
