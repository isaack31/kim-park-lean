import GrowthTransfer
import GrowthLip
import GBands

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

lemma paper_increment {x : ℝ} (h : 25/42 < x ∧ x < 480/133) :
    1/100 < x ∧ x < 20 :=
  ⟨lt_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩

private theorem profile_step {m n : ℕ} (hm : 3 ≤ m) (hn : 2200 ≤ n)
    {r η : ℝ} (profile : Profile m r η) :
    (25/42 < (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) ∧
      (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) < 480/133) ∧
    0.1/(n:ℝ)^2 ≤ r^n * (B m m (n-1):ℝ) ∧
    |(ratio m n:ℝ) - 1/(r*exp η)| ≤ 10/(n:ℝ) := by
  have d := profile.data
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
  have h := trace_increment (reflectSign t) v (fun _ hx => profile.jump b g hx eq)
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
  obtain ⟨r,η,h⟩ := all_profiles m hm
  exact ⟨r,η,h.data⟩

theorem analytic_strict (m n : ℕ) (hm : 3 ≤ m) (hn : 2200 ≤ n) :
    25/42 < (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) ∧
      (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) < 480/133 := by
  obtain ⟨_,_,p⟩ := all_profiles m hm
  exact (profile_step hm hn p).1

theorem analytic_growth (m n : ℕ) (hm : 3 ≤ m) (hn : 2200 ≤ n) :
    1/100 < (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) ∧
      (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) < 20 :=
  paper_increment (analytic_strict m n hm hn)

open KimPark.Sharp.Cert

/-- At a critical point the first moment is one. When the radius
is multiplied by q ≤ 1, each monomial retains at most q of its value. -/
private lemma radius_eq {m : ℕ} {r η s ξ : ℝ}
    (d : RealData m r η) (e : RealData m s ξ) (le : r ≤ s) : r = s := by
  have one {x y : ℝ} (a : RealData m x y) : val m x y 1 = 1 := by
    have eq := (values m x y).2
    rw [gradient,a.characteristic.2,Complex.one_re] at eq
    linarith
  have py : η ≤ ξ := exp_le_exp.mp (hasSum_le (fun i =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.series.positive.le le i) (by positivity))
    d.series.forests e.series.forests)
  obtain ⟨t,g⟩ := exists_row m e.series.positive e.series.small ξ
  obtain ⟨b,h,mono⟩ := g.smaller e.series.positive le_rfl py
  have pos := div_pos d.series.positive e.series.positive
  have q := (div_le_one e.series.positive).mpr le
  obtain ⟨a,k,eq⟩ := h.scales pos q
  rw [mul_div_cancel₀ _ e.series.positive.ne'] at k
  have bound : a.d₁ ≤ t.d₁*(r/s) := by
    refine hasSum_le ?_ a.m1 (t.m1.mul_right _)
    intro i
    rw [eq, pow_succ,← mul_assoc, mul_right_comm (t.p i)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (b.nonneg i) (pow_le_one₀ pos.le q)).trans (mono i)) pos.le)
      (by positivity)
  rw [k.exact.2.1,g.exact.2.1,one d,one e,one_mul] at bound
  exact le_antisymm le ((one_le_div e.series.positive).mp bound)

private lemma profile_of_data {m : ℕ} {r η : ℝ} (hm : 3 ≤ m) (d : RealData m r η) :
    Profile m r η := by
  obtain ⟨s,ξ,p⟩ := all_profiles m hm
  have eq := (le_total r s).elim (radius_eq d p.data) (fun l => (radius_eq p.data d l).symm)
  subst s
  have h := exp_injective (d.series.forests.unique p.data.series.forests)
  subst ξ
  exact p

theorem analytic_step {m n : ℕ} (hm : 3 ≤ m) (hn : 2200 ≤ n)
    {r η : ℝ} (d : RealData m r η) :
    (1/100 < (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) ∧
      (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) < 20) ∧
    0.1/(n:ℝ)^2 ≤ r^n * (B m m (n-1):ℝ) ∧
    |(ratio m n:ℝ) - 1/(r*exp η)| ≤ 10/(n:ℝ) :=
  (profile_step hm hn (profile_of_data hm d)).imp_left paper_increment

end KimPark.Increment
