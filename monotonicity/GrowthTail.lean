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

theorem below_unrestricted {m : ℕ} {r η : ℝ} (d : RealData m r η) (hm : 3 ≤ m) :
    1/(r*exp η) < sSup ratios := by
  obtain ⟨ρ,ξ,b,pt,_,_,lub,_⟩ := KimPark.Sharp.sharp
  have pr : 0 < ρ := by linarith [b.left]
  have qr : ρ ≤ 0.25 := by linarith [b.right]
  have hr := d.radius_gt (by omega) qr pt.trees pt.critical
  have loss := cycle_loss pr qr hr.le (exp_le_one_iff.mpr (by linarith [b.lo])) pt.trees
    (cycles (finite_le_diag m) d.series.positive.le d.series.small)
    (cycles (b := groups) (fun _ => le_rfl) pr.le qr)
  have height := critical_order (d.correction (by omega)) pt.critical.symm loss
  rw [lub.csSup_eq ⟨_,3,1,by decide,by decide,rfl⟩]
  exact one_div_lt_one_div_of_lt (by positivity) ((mul_lt_mul_of_pos_right hr (exp_pos ξ)).trans_le
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr height.le) d.series.positive.le))

theorem limit_range {m : ℕ} {r η : ℝ} (d : RealData m r η) (hm : 3 ≤ m) :
    2 ≤ 1/(r*exp η) ∧ 1/(r*exp η) ≤ 2.33 := by
  have hr := d.series.positive
  refine ⟨?_, (below_unrestricted d hm).le.trans (by linarith [optimal_constant.2.1])⟩
  rw [le_div_iff₀ (by positivity)]
  have he := (exp_le_exp.mpr (show η ≤ 0.65 by linarith [d.high])).trans exp_small
  linarith [mul_le_mul d.series.small he (exp_pos η).le (by norm_num)]

theorem analytic_step {m n : ℕ} (hm : 3 ≤ m) (hn : 2200 ≤ n)
    {r η : ℝ} (d : RealData m r η) :
    (1/100 < (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) ∧
      (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) < 20) ∧
    0.1/(n:ℝ)^2 ≤ r^n * (B m m (n-1):ℝ) ∧
    |(ratio m n:ℝ) - 1/(r*exp η)| ≤ 10/(n:ℝ) := by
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
  obtain ⟨inc,hl,approx⟩ := h
  refine ⟨inc,?_,approx⟩
  have hw := mass_pos hn
  simp only [normalized,scaled,if_neg (by omega : n ≠ 0),zero_mul,zero_sub,mul_neg,neg_neg] at hl
  have q := (le_div_iff₀ hw).mp hl
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have z := mul_le_mul_of_nonneg_right pi_lt_four.le
    (show 0 ≤ r^n * (B m m (n-1):ℝ) by positivity)
  have e : 4/(n:ℝ)^2 = 40*(0.1/(n:ℝ)^2) := by ring
  have l := mass_lower hn
  rw [e] at l
  linarith only [q,z,l,show 0 < 0.1/(n:ℝ)^2 by positivity]

theorem real_parameters (m : ℕ) (hm : 3 ≤ m) : ∃ r η, RealData m r η := by
  obtain ⟨_,_,_,_,tests⟩ := all_endpoints m hm
  exact tests.corners.imp fun _ h => h.imp fun _ c => c.moments.realData

theorem analytic_growth (m n : ℕ) (hm : 3 ≤ m) (hn : 2200 ≤ n) :
    1/100 < (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) ∧
      (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) < 20 := by
  obtain ⟨_,_,d⟩ := real_parameters m hm
  exact (analytic_step hm hn d).1

end KimPark.Increment

#print axioms KimPark.Increment.analytic_growth
