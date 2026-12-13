import Growth

/-! Identify the limit with the value at the true positive convergence radius.
The same estimates that prove strict growth give a polynomial lower bound
for the tree coefficients at that point. -/
noncomputable section
namespace KimPark.Increment
open Real MeasureTheory Set KimPark.Sharp Filter Topology
set_option maxHeartbeats 1400000

private theorem scale_gap {x a v C : ℝ} (px : 2300 ≤ x)
    (pa : 0.58 ≤ a) (pv : |v| ≤ 2/x) (hc : 2 ≤ C) (hc' : C ≤ 2.33) :
    |C*a/(a+v)-C| ≤ 10/x := by
  have p : 0 < x := by linarith
  have u : 2/x ≤ 0.01 := (div_le_iff₀ p).mpr (by linarith)
  have l : 0.57 ≤ a+v := by linarith [(abs_le.mp pv).1]
  have z : 0 < a+v := by linarith
  have eq : C*a/(a+v)-C = -(C*v)/(a+v) := by field_simp; ring
  rw [eq,abs_div,abs_of_pos z,abs_neg,abs_mul,abs_of_pos (show 0 < C by linarith)]
  refine (div_le_div₀ (by positivity) (mul_le_mul hc' pv (abs_nonneg v) (by norm_num))
    (by norm_num : (0:ℝ) < 0.57) l).trans ?_
  field_simp
  norm_num

private theorem trace_size {n : ℕ} {a b : ℕ → ℝ} {J K : ℝ → ℝ}
    (s : Continuation a J) (t : Continuation b K)
    (bound : ∀ δ ∈ Ioc (0:ℝ) 0.018, JumpBounds δ (J δ) (K δ))
    (hn : 2300 ≤ n) :
    let W := area (weight n)
    0.58 ≤ normalized W (a n) ∧ |normalized W (b n)| ≤ 2/(n:ℝ) := by
  have hn' : 2300 ≤ (n:ℝ) := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith
  let W := area (weight n)
  have hw : 0 < W := mass_pos hn
  have e := jump_envelope s t bound n
  have lo := (e.moments hn).alo
  have bl := (e.moments hn).blo
  let X := fun x => weight n x*u x
  have hx : av W X ≤ 1.5/(n:ℝ) := (div_le_iff₀ hw).mpr (beta_bounds hn).1
  have bnd : av W (density K n) ≤ (1.02*0.86)*av W X := by
    refine av_dominates hw e.cg ((weight_cont n).mul u_cont) _ ?_
    intro x h
    linarith only [e.high x h,mul_le_mul_of_nonneg_right (e.hi x h) (u_range h).1]
  have eps : 1/(n:ℝ)^2/5000 ≤ 0.001/(n:ℝ) := by field_simp; linarith
  have small : 0.001/(n:ℝ) ≤ 0.01 := by field_simp; linarith
  have s0 := (abs_le.mp (trace_approx s hn le_rfl)).1
  have t0 := trace_approx t hn le_rfl
  change 0.58 ≤ normalized W (a n) ∧ |normalized W (b n)| ≤ 2/(n:ℝ)
  constructor
  · linarith only [lo,eps,small,s0]
  · have h := abs_sub_abs_le_abs_sub (normalized W (b n)) (av W (density K n))
    rw [abs_of_nonneg bl] at h
    refine le_trans (b := 0.001/(n:ℝ)+(1.02*0.86)*(1.5/(n:ℝ))) ?_ ?_
    · linarith only [h,t0,bnd,hx,eps]
    · field_simp
      norm_num

private theorem size_and_limit {m n : ℕ} {r η : ℝ} (d : RealData m r η)
    (hm : 3 ≤ m) (hn : 2300 ≤ n) :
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
  obtain ⟨hl,hu⟩ := trace_size (reflectSign t) v (fun _ hx => bounds_on_branch b g hx eq) hn
  have hn' : 2300 ≤ (n:ℝ) := by exact_mod_cast hn
  have hw := mass_pos hn
  constructor
  · simp only [normalized,scaled,if_neg (by omega : n ≠ 0),zero_mul,zero_sub,mul_neg,neg_neg] at hl
    have q := (le_div_iff₀ hw).mp hl
    have p : (0:ℝ) < n := by linarith
    have z := mul_le_mul_of_nonneg_right pi_lt_four.le
      (show 0 ≤ r^n * (B m m (n-1):ℝ) by positivity)
    have e : 4/(n:ℝ)^2 = 40*(0.1/(n:ℝ)^2) := by ring
    have l := mass_lower hn
    rw [e] at l
    linarith only [q,z,l,show 0 < 0.1/(n:ℝ)^2 by positivity]
  · rw [← recover_ratio hm hw hc hr n (by omega)]
    exact scale_gap hn' hl hu range.1 range.2

theorem finite_lub {m : ℕ} {r η : ℝ} (d : RealData m r η) (hm : 3 ≤ m) :
    IsLUB ((fun i => (ratio m i:ℝ)) '' Ici 2) (1/(r*exp η)) := by
  have lim : Tendsto (fun n => (ratio m n:ℝ)) atTop (𝓝 (1/(r*exp η))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
        (tendsto_const_div_atTop_nhds_zero_nat 10))
    filter_upwards [eventually_ge_atTop (2300:ℕ)] with n hn
    rw [Real.norm_eq_abs]
    exact (size_and_limit d hm hn).2
  constructor
  · rintro _ ⟨i,hi,rfl⟩
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop i] with j hj
    exact Rat.cast_le.mpr ((strict_growth m hm).monotoneOn hi (le_trans hi hj) hj)
  · intro c bound
    apply le_of_tendsto lim
    filter_upwards [eventually_ge_atTop (2:ℕ)] with i hi
    exact bound ⟨i,hi,rfl⟩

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

/-- A polynomial lower bound at r prevents convergence at any larger
point. The summable endpoint itself is part of the real data. -/
theorem actual_radius {m : ℕ} {r η : ℝ} (d : RealData m r η)
    (lower : ∀ n : ℕ, 2300 ≤ n → 0.1/(n:ℝ)^2 ≤ r^n * (B m m (n-1):ℝ))
    (x : ℝ) (px : 0 ≤ x) : Summable (row (F m) x) ↔ x ≤ r := by
  refine ⟨fun s => ?_,fun le => row_down px le d.series.forests.summable⟩
  by_contra! h
  have pr := d.series.positive
  have xp := pr.trans h
  have g := tendsto_pow_const_mul_const_pow_of_lt_one 2 (div_nonneg pr.le px)
    ((div_lt_one xp).mpr h)
  have lim := g.mul s.tendsto_atTop_zero
  rw [zero_mul] at lim
  obtain ⟨n,hn,lt⟩ := ((eventually_ge_atTop (2300 : ℕ)).and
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
  actual_radius d (fun _ hn => (size_and_limit d hm hn).1) x px

end KimPark.Increment
