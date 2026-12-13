import GrowthTrace
import Sharp

/-! No boundary or coefficient estimates are hypotheses of analytic_growth.
The nine certified endpoint boxes construct the actual counting series. -/
noncomputable section
namespace KimPark.Increment
open Real MeasureTheory Set KimPark.Sharp
set_option maxHeartbeats 1300000

lemma recover_ratio {m : ℕ} (hm : 3 ≤ m) {W C r : ℝ} (hw : 0 < W)
    (hc : 0 < C) (hr : 0 < r) (j : ℕ) (hj : 1 ≤ j) :
    quotient (fun i => -scaled m r 0 i) (scaled m r C) W C j = (ratio m j : ℝ) := by
  obtain _|i := j
  · omega
  rw [realRatio]
  have pf := posF m i hm
  have pp := pi_pos
  simp only [quotient,normalized,scaled, Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,
    zero_mul,zero_sub,mul_neg,neg_neg]
  rw [show r^(i+1)*B m m i*π/W + r^(i+1)*(C*F m i-B m m i)*π/W =
    r^(i+1)*C*F m i*π/W by ring]
  field_simp

private theorem analytic_step {m n : ℕ} (hm : 3 ≤ m) (hn : 2300 ≤ n)
    {r η : ℝ} (d : RealData m r η) :
    1/100 < (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) ∧
      (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) < 20 := by
  let C := 1/(r*exp η)
  have hr := d.series.positive
  have hc : 0 < C := by unfold C; positivity
  have eq : C*r*exp η = 1 := by unfold C; field_simp
  have range := limit_range d hm
  have b := bounds_of_real hr.le d.series.small d.low d.high d.coefficients
  let s := d.series.circle
  let g := s.branch (b.strip s) b.inner
  let t := s.continuation (C := 0) le_rfl (by norm_num) (b.strip s) b.inner g
  let v := s.continuation (C := C) hc.le range.2 (b.strip s) b.inner g
  have h := trace_increment (reflectSign t) v (fun _ hx => bounds_on_branch b g hx eq)
    hn range.1 range.2
  dsimp only at h
  rw [recover_ratio hm (mass_pos hn) hc hr (n+1) (by omega),
    recover_ratio hm (mass_pos hn) hc hr n (by omega)] at h
  exact h

theorem real_parameters (m : ℕ) (hm : 3 ≤ m) : ∃ r η, RealData m r η := by
  obtain ⟨_,_,_,_,tests⟩ := all_endpoints m hm
  -- Both forms of the endpoint certificate give the same moment data.
  first
  | exact tests.corners.imp fun _ h => h.imp fun _ c => c.moments.realData
  | exact tests.box.corner_tests.imp fun _ h => h.imp fun _ c => c.data.moments.realData

theorem analytic_growth (m n : ℕ) (hm : 3 ≤ m) (hn : 2300 ≤ n) :
    1/100 < (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) ∧
      (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) < 20 := by
  obtain ⟨_,_,d⟩ := real_parameters m hm
  exact analytic_step hm hn d

end KimPark.Increment

#print axioms KimPark.Increment.analytic_growth
