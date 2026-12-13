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

def reflectSign {a : ℕ → ℝ} {J : ℝ → ℝ} (s : Continuation a J) :
    Continuation (fun n => -a n) (fun x => -J x) where
  G w := -s.G w
  continuous := s.continuous.neg
  analytic := s.analytic.neg
  series := by
    intro θ h
    simpa only [Complex.ofReal_neg,neg_mul] using (s.series θ h).neg
  bounded := by intro θ h; rw [norm_neg]; exact s.bounded θ h
  lips := by
    intro x h
    rw [neg_sub_neg,← neg_sub,s.lips x h,Complex.ofReal_neg,neg_mul]

theorem two_sided {a : ℕ → ℝ} {J : ℝ → ℝ} (s : Continuation a J) (n : ℕ) :
    |a n - area (density J n)/π| ≤ 3/1.018^n := by
  have t := deform (s.weighted n) s.regular
  have v := deform ((reflectSign s).weighted n) (reflectSign s).regular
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

private theorem from_lip {A δ J : ℝ} (l : Lip A δ J) (ha : A = 1)
    (hd : 0 < δ) (hu : δ ≤ 0.018) (h0 : 0 ≤ l.h) : JumpBounds δ l.b J := by
  subst A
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
  let l := b.lip C g h
  have p := h.1
  have q := h.2
  have hx : log (1+δ) ∈ Icc 0 width :=
    ⟨log_nonneg (by linarith),log_le_log (by linarith) (by linarith)⟩
  have he : -traceJump m r 0 g.Y δ = l.b := by
    rw [traceJump_eq m r 0 η g.Y p.le]
    simp only [zero_mul,zero_sub,neg_neg]
    rfl
  rw [he]
  exact from_lip l hc p q (sub_nonneg.mpr (g.inside _ (positive_band hx)).2.1)

end KimPark.Increment
