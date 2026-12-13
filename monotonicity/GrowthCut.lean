import GrowthBase
import Conjectures.KPRadii
import Conjectures.KPCriticalLower
import Conjectures.KPAngles

/-! Simultaneous traces on the same analytic branch, for T and C z F - T.
We need the size of both jumps and a two-sided contour error. -/
noncomputable section
namespace KimPark.Increment
open Real MeasureTheory Set KimPark.Sharp
set_option maxHeartbeats 1400000

private def flipTrace {n : ℕ} {a : ℝ} {J : ℝ → ℝ} (t : StripTrace n J a) :
    StripTrace n (fun x => -J x) (-a) where
  f w := -t.f w
  continuous := t.continuous.neg
  analytic := t.analytic.neg
  inner := by rw [intervalIntegral.integral_neg,t.inner,mul_neg,Complex.ofReal_neg]
  outer := by intro θ h; rw [norm_neg]; exact t.outer θ h
  jump := by
    intro x h
    rw [neg_sub_neg,← neg_sub, t.jump x h,neg_div,Complex.ofReal_neg,neg_mul]

theorem two_sided {a : ℕ → ℝ} {J : ℝ → ℝ} (s : Continuation a J) (n : ℕ) :
    |a n - area (density J n)/π| ≤ 3/1.018^n := by
  have t := deform (s.weighted n) s.regular
  have v := deform (flipTrace (s.weighted n)) s.regular.neg
  have eq : density (fun x => -J x) n = fun x => -density J n x := by
    funext x; simp only [density,neg_div]
  rw [eq,intervalIntegral.integral_neg,neg_div] at v
  unfold area
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Both estimates refer to the same positive b, the imaginary part of log F. -/
structure JumpBounds (δ b J : ℝ) : Prop where
  lo : 0.59*√δ ≤ b
  hi : b ≤ 0.86*√δ
  low : 0.34*u δ*b ≤ J
  high : J ≤ 1.02*u δ*b

private theorem from_lip {δ J : ℝ} (l : Lip 1 δ J)
    (hd : 0 < δ) (hu : δ ≤ 0.018) (h0 : 0 ≤ l.h) : JumpBounds δ l.b J := by
  obtain ⟨H,_,sq⟩ := lip_bounds hd hu l.positive l.derivative l.dlo l.dhi l.lo l.up l.coslo l.coshi
  have p := l.positive
  have hh : l.h ≤ 0.01 := by linarith
  have t : 0.53*δ ≤ l.L := by linarith [l.lo,mul_le_mul_of_nonneg_left hh hd.le]
  have low : 0.59*√δ ≤ l.b := by
    nlinarith [mul_le_mul_of_nonneg_left l.dhi (sq_nonneg l.b),l.coshi,
      Real.sq_sqrt hd.le,Real.sqrt_nonneg δ]
  have high : l.b ≤ 0.86*√δ := by
    nlinarith [mul_le_mul_of_nonneg_left l.dlo (sq_nonneg l.b),l.coslo,l.up,
      Real.sq_sqrt hd.le,Real.sqrt_nonneg δ]
  have hsin : l.b*(1-0.8*δ/6) ≤ sin l.b := by
    linarith [sine_lower p.le,mul_le_mul_of_nonneg_left sq p.le]
  have he : 1-0.51*δ ≤ exp (-l.h) := by linarith [add_one_le_exp (-l.h)]
  have he' : 1+0.48*δ ≤ (1+δ)*exp (-l.h) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by linarith))
    nlinarith
  have es := mul_le_mul he' hsin (mul_nonneg p.le (by linarith)) (by linarith)
  have bd : 1+0.34*δ ≤ (1+0.48*δ)*(1-0.8*δ/6) := by nlinarith
  have uq : u δ ≤ δ := by unfold u; rw [div_le_iff₀ (by linarith)]; nlinarith
  have ul : δ ≤ 1.02*u δ := by
    unfold u; rw [← mul_div_assoc,le_div_iff₀ (by linarith)]; nlinarith
  refine ⟨low,high,?_,?_⟩
  · refine le_trans ?_ l.value.ge
    rw [one_mul]
    linarith [mul_le_mul_of_nonneg_left bd p.le,mul_le_mul_of_nonneg_right uq p.le]
  · have ee : (1+δ)*exp (-l.h) ≤ 1+δ :=
      mul_le_of_le_one_right (by linarith) (exp_le_one_iff.mpr (by linarith))
    refine le_trans l.value.le ?_
    rw [one_mul]
    linarith [mul_le_mul_of_nonneg_right ul p.le,
      mul_le_mul_of_nonneg_right ee p.le,
      mul_le_mul_of_nonneg_left (Real.sin_le p.le) (show 0 ≤ (1+δ)*exp (-l.h) by positivity)]

theorem bounds_on_branch {m : ℕ} {r η C δ : ℝ} (b : Bounds m r η)
    (g : Branch (Phi m r) η) (h : δ ∈ Ioc (0:ℝ) 0.018) (hc : C*r*exp η = 1) :
    JumpBounds δ (-traceJump m r 0 g.Y δ) (traceJump m r C g.Y δ) := by
  let x := log (1+δ)
  let w := (x : ℂ)
  let y := g.Y w
  have p := h.1
  have q := h.2
  have hx : x ∈ Icc 0 width :=
    ⟨log_nonneg (by linarith),log_le_log (by linarith) (by linarith)⟩
  have hw : w ∈ KimPark.Sharp.upper := positive_band hx
  have ax : w.im = 0 := rfl
  have eq : excess w.re = δ := by
    change exp (log (1+δ))-1 = δ
    rw [exp_log (by linarith : 0 < 1+δ)]
    ring
  have f : Phi m r w y = y := g.fixed w (upper_band hw)
  have hy : y ∈ window η := g.inside w hw
  have a := hy.2.1
  have j : 0 < y.im := by
    rcases hy.2.2.eq_or_lt with e|e
    · have h0 := (b.real_fixed hw ax a e.symm f).2
      linarith
    · exact e
  let row := b.rows w hw y.re a
  let t := Classical.choose row
  have d : Radial t.toWeights y.re η δ := eq ▸ Classical.choose_spec row
  have h1 := t.axisSlope (y := y) rfl ax j.le
  rw [f] at h1
  have hk : 1 ≤ t.d₁ := by nlinarith
  obtain ⟨dh,dlo,dhi,lo,hi⟩ := d.steep hk
  have cap : y.im^2 ≤ 0.03 := by
    have m1 := t.size (y := y) rfl
    rw [f] at m1
    have m2 : ‖y‖ ≤ η+0.014 := by linarith [d.size]
    have m3 : η-0.01 ≤ y.re := by linarith
    nlinarith [b.low,b.high,Complex.sq_norm_sub_sq_re y,norm_nonneg y]
  obtain ⟨l,u⟩ := t.axisDeficit (y := y) rfl ax j.le
  rw [f] at l u
  have e4 := (d.near (by linarith)).2.2.2.1
  have z : 0.96*t.d₂/2 ≤ t.d₂/2-t.d₄*y.im^2/24 := by
    nlinarith [mul_le_mul_of_nonneg_right e4 (sq_nonneg y.im),
      mul_le_mul_of_nonneg_right cap (show 0 ≤ t.d₂ by linarith)]
  have val : traceJump m r C g.Y δ = 1*(1+δ)*exp (-(η-y.re))*sin y.im-y.im := by
    rw [traceJump_eq m r C η g.Y p.le]
    rw [hc]
  let l' : Lip 1 δ (traceJump m r C g.Y δ) :=
    ⟨y.im,η-y.re,t.d₂,t.M-y.re,j,dh,dlo,dhi,lo,hi,
      by linarith [mul_le_mul_of_nonneg_left z (sq_nonneg y.im)],by linarith,val⟩
  have e : -traceJump m r 0 g.Y δ = y.im := by
    rw [traceJump_eq m r 0 η g.Y p.le]
    simp [y,w,x]
  rw [e]
  exact from_lip l' p q (sub_nonneg.mpr a)

theorem limit_range {m : ℕ} {r η : ℝ} (d : RealData m r η) (hm : 3 ≤ m) :
    2 ≤ 1/(r*exp η) ∧ 1/(r*exp η) ≤ 2.33 := by
  obtain ⟨ρ,ξ,box,pt,_⟩ := critical_lower
  have pr : 0 < ρ := by linarith [box.left]
  have hr := d.series.positive
  have rle := d.radius_gt (by omega) (by linarith [box.right]) pt.trees pt.critical
  have loss := cycle_loss pr (by linarith [box.right]) rle.le
    (exp_le_one_iff.mpr (by linarith [box.lo])) pt.trees
    (cycles (finite_le_diag m) hr.le d.series.small)
    (cycles (b := groups) (fun _ => le_rfl) pr.le (by linarith [box.right]))
  have a := critical_factor pr rle.le (critical_order (d.correction (by omega)) pt.critical.symm loss).le
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have he := (exp_le_exp.mpr (show η ≤ 0.65 by linarith [d.high])).trans exp_small
    linarith [mul_le_mul d.series.small he (exp_pos η).le (by norm_num)]
  · refine le_trans ?_ (show 1/(ρ*exp ξ) ≤ 2.33 by linarith [box.interval.2])
    rw [div_le_iff₀ (by positivity)]
    linarith

end KimPark.Increment
