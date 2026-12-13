import Growth

/-! Identify the limit with the value at the true positive convergence radius.
The same estimates that prove strict growth give a polynomial lower bound
for the tree coefficients at that point. -/
noncomputable section
namespace KimPark.Increment
open Real MeasureTheory Set KimPark.Sharp Filter Topology
set_option maxHeartbeats 1400000

theorem finite_lub {m : ℕ} {r η : ℝ} (d : RealData m r η) (hm : 3 ≤ m) :
    IsLUB ((fun i => (ratio m i:ℝ)) '' Ici 2) (1/(r*exp η)) := by
  have lim : Tendsto (fun n => (ratio m n:ℝ)) atTop (𝓝 (1/(r*exp η))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
        (tendsto_const_div_atTop_nhds_zero_nat 10))
    filter_upwards [eventually_ge_atTop (2200:ℕ)] with n hn
    rw [Real.norm_eq_abs]
    exact (analytic_step hm hn d).2.2
  rw [← Set.range_restrict]
  exact isLUB_of_tendsto_atTop
    (fun i j h => Rat.cast_le.mpr ((strict_growth m hm).monotoneOn i.2 j.2 h))
    ((tendsto_comp_val_Ici_atTop (a := 2)).mpr lim)

/-- A polynomial lower bound at r prevents convergence at any larger
point. The summable endpoint itself is part of the real data. -/
theorem actual_radius {m : ℕ} {r η : ℝ} (d : RealData m r η)
    (lower : ∀ n : ℕ, 2200 ≤ n → 0.1/(n:ℝ)^2 ≤ r^n * (B m m (n-1):ℝ))
    (x : ℝ) (px : 0 ≤ x) : Summable (row (F m) x) ↔ x ≤ r := by
  refine ⟨fun s => ?_,fun le => row_down px le d.series.forests.summable⟩
  by_contra! h
  have pr := d.series.positive
  have xp := pr.trans h
  have g := tendsto_pow_const_mul_const_pow_of_lt_one 2 (div_nonneg pr.le px)
    ((div_lt_one xp).mpr h)
  have lim := g.mul s.tendsto_atTop_zero
  rw [zero_mul] at lim
  obtain ⟨n,hn,lt⟩ := ((eventually_ge_atTop (2200 : ℕ)).and
    (lim.eventually_lt_const (show (0:ℝ) < 0.1 by norm_num))).exists
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have comp : B m m (n-1) ≤ F m n := by
    obtain _|j := n
    · omega
    · exact (canonical m).T_le_F (j+1)
  have bound := (lower n hn).trans (mul_le_mul_of_nonneg_left
    (show (B m m (n-1):ℝ) ≤ F m n by exact_mod_cast comp) (pow_nonneg pr.le n))
  apply lt.not_ge
  change (0.1:ℝ) ≤ (n:ℝ)^2 * (r/x)^n * ((F m n:ℝ)*x^n)
  calc
    _ ≤ r^n * (F m n:ℝ) * (n:ℝ)^2 := (div_le_iff₀ (sq_pos_of_pos pos)).mp bound
    _ = _ := by
      rw [div_pow]
      field_simp

theorem radius_iff {m : ℕ} {r η : ℝ} (d : RealData m r η) (hm : 3 ≤ m)
    (x : ℝ) (px : 0 ≤ x) : Summable (row (F m) x) ↔ x ≤ r :=
  actual_radius d (fun _ hn => (analytic_step hm hn d).2.1) x px

end KimPark.Increment
