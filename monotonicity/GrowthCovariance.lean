import GrowthTrace

/-! A two-sided covariance estimate. The unknown centre c is the mean
for the actual first density. The upper quadratic is evaluated about
d = 3/(2n) instead, since the mean minimizes the second moment. -/
noncomputable section
namespace KimPark.Increment
open Real Set KimPark.Sharp
set_option maxHeartbeats 2300000

structure FineEnvelope (n : ℕ) (f g : ℝ → ℝ) : Prop where
  cf : Reg f
  cg : Reg g
  lo : ∀ x ∈ Ioo (0:ℝ) 0.018, 0.686*weight n x ≤ f x
  hi : ∀ x ∈ Ioo (0:ℝ) 0.018, f x ≤ 0.763*weight n x
  low : ∀ x ∈ Ioo (0:ℝ) 0.018, 0.69*u x*f x ≤ g x
  high : ∀ x ∈ Ioo (0:ℝ) 0.018, g x ≤ 0.86*u x*f x

private def parabola (p q c w x : ℝ) :=
  p*(w*x^2) - (2*q*c*(w*x)-q*c^2*w)

private def centered (c a f g x : ℝ) :=
  g*x-c*g-a*(f*x-c*f)

private lemma sandwich {f g w x : ℝ} (c d : ℝ) (hw : 0 < w)
    (fl : 0.686*w ≤ f) (fh : f ≤ 0.763*w)
    (gl : 0.69*x*f ≤ g) (gh : g ≤ 0.86*x*f) :
    parabola 0.4647 0.485 c w x ≤ centered c (0.775*c) f g x ∧
    centered c (0.775*c+1.686*(d-c)) f g x ≤ parabola 0.66351 0.64321 d w x := by
  have pf : 0 < f := by linarith
  have err := mul_nonneg (sub_nonneg.mpr gl) (sub_nonneg.mpr gh)
  have bound : 0.0265625*f ≤ 0.0203*w := by linarith
  have l : 0.485*w ≤ 0.707*f := by linarith
  have u : 0.843*f ≤ 0.64321*w := by linarith
  have lo : 0.707*f*(x-c)^2-0.0265625*f*x^2 ≤ centered c (0.775*c) f g x := by
    apply le_of_mul_le_mul_left _ pf
    unfold centered
    linarith only [err,sq_nonneg (g-0.775*x*f+0.136*f*(x-c))]
  have hi : centered c (0.775*c) f g x ≤ 0.843*f*(x-c)^2+0.0265625*f*x^2 := by
    apply le_of_mul_le_mul_left _ pf
    unfold centered
    linarith only [err,sq_nonneg (g-0.775*x*f-0.136*f*(x-c))]
  have b := mul_le_mul_of_nonneg_right bound (sq_nonneg x)
  unfold centered at *
  unfold parabola
  constructor
  · linarith only [lo,b,mul_le_mul_of_nonneg_right l (sq_nonneg (x-c))]
  · linarith only [hi,b,mul_le_mul_of_nonneg_right u (sq_nonneg (x-d)),
      mul_nonneg pf.le (sq_nonneg (d-c))]

private lemma parabola_av {w : ℝ → ℝ} (hw : Reg w) (hp : 0 < area w) (p q c : ℝ) :
    Reg (fun x => parabola p q c (w x) (u x)) ∧
    av (area w) (fun x => parabola p q c (w x) (u x)) =
      p*av (area w) (fun x => w x*(u x)^2) -
      (2*q*c*av (area w) (fun x => w x*u x)-q*c^2) := by
  have m := hw.mul u_cont
  have n := hw.mul (u_cont.pow 2)
  have l : Reg (fun x => 2*q*c*(w x*u x)) := continuousOn_const.mul m
  have j : Reg (fun x => q*c^2*w x) := continuousOn_const.mul hw
  refine ⟨(continuousOn_const.mul n).sub (l.sub j),?_⟩
  unfold parabola
  rw [av_sub _ (continuousOn_const.mul n) (l.sub j),av_sub _ l j,
    av_scale,av_scale,av_scale,av_self hp,mul_one]

private lemma centered_av {f g : ℝ → ℝ} {W c : ℝ} (hf : Reg f) (hg : Reg g)
    (eq : c*av W f = av W (fun x => f x*u x)) (a : ℝ) :
    Reg (fun x => centered c a (f x) (g x) (u x)) ∧
    av W (fun x => centered c a (f x) (g x) (u x)) =
      av W (fun x => g x*u x)-c*av W g := by
  have l : Reg (fun x => g x*u x-c*g x) := (hg.mul u_cont).sub (continuousOn_const.mul hg)
  have j : Reg (fun x => f x*u x-c*f x) := (hf.mul u_cont).sub (continuousOn_const.mul hf)
  refine ⟨l.sub (continuousOn_const.mul j),?_⟩
  unfold centered
  rw [av_sub _ l (continuousOn_const.mul j),av_sub _ (hg.mul u_cont) (continuousOn_const.mul hg),
      av_scale,av_scale,av_sub _ (hf.mul u_cont) (continuousOn_const.mul hf),av_scale,
      eq,sub_self,mul_zero,sub_zero]

namespace FineEnvelope
variable {n : ℕ} {f g : ℝ → ℝ} (e : FineEnvelope n f g)
include e

theorem coarse : Envelope n f g := by
  refine ⟨e.cf,e.cg,?_,?_,?_,?_⟩
  all_goals
    intro x hx
    have pw : 0 ≤ weight n x := by have := hx.1; unfold weight; positivity
    have pf : 0 ≤ f x := by linarith only [e.lo x hx,pw]
    have px := mul_nonneg (u_range hx).1 pf
    linarith only [pw,px,e.low x hx,e.high x hx,e.lo x hx,e.hi x hx]

theorem covariance (hn : 2200 ≤ n) :
    let W := area (weight n)
    let A := av W f
    let Q := av W (fun x => f x*u x)
    let B := av W g
    let Z := av W (fun x => g x*u x)
    let k := 1/(n:ℝ)^2
    0.686 ≤ A ∧ 0.64*A*k ≤ A*Z-Q*B ∧ A*Z-Q*B ≤ 1.043*A*k := by
  let w := weight n
  let W := area w
  let A := av W f
  let Q := av W (fun x => f x*u x)
  let B := av W g
  let Z := av W (fun x => g x*u x)
  let X := av W (fun x => w x*u x)
  let Y := av W (fun x => w x*(u x)^2)
  let k := 1/(n:ℝ)^2
  let c := Q/A
  let d := 1.5/(n:ℝ)
  have hw : 0 < W := mass_pos hn
  have cw : Reg w := weight_cont n
  have al : 0.686 ≤ A := by
    simpa only [show av W w = 1 from av_self hw,mul_one] using av_lower hw cw e.cf 0.686 e.lo
  have pa : 0 < A := by linarith only [al]
  have pc : 0 ≤ c := div_nonneg (e.coarse.moments hn).1.qlo pa.le
  have pd : 0 ≤ d := by unfold d; positivity
  have ac : c*A = Q := div_mul_cancel₀ _ pa.ne'
  obtain ⟨rl,el⟩ := parabola_av cw hw 0.4647 0.485 c
  obtain ⟨ru,eu⟩ := parabola_av cw hw 0.66351 0.64321 d
  obtain ⟨sl,vl⟩ := centered_av e.cf e.cg ac (0.775*c)
  obtain ⟨su,vu⟩ := centered_av e.cf e.cg ac (0.775*c+1.686*(d-c))
  have point (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 0.018) := sandwich c d
    (show 0 < weight n x by have := hx.1; unfold weight; positivity)
    (e.lo x hx) (e.hi x hx) (e.low x hx) (e.high x hx)
  have l := av_mono hw rl sl (fun x hx => (point x hx).1)
  have u' := av_mono hw su ru (fun x hx => (point x hx).2)
  rw [el,vl] at l
  rw [eu,vu] at u'
  change 0.4647*Y - (2*0.485*c*X-0.485*c^2) ≤ Z-c*B at l
  change Z-c*B ≤ 0.66351*Y - (2*0.64321*d*X-0.64321*d^2) at u'
  obtain ⟨xl,xh,yh,yl⟩ := beta_bounds hn
  have mx : X ≤ d := (div_le_iff₀ hw).mpr xh
  have xmin : 1.499/(n:ℝ) ≤ X := (le_div_iff₀ hw).mpr xl
  have ymin : 3.74*k ≤ Y := by
    apply (le_div_iff₀ hw).mpr
    convert yl using 1; unfold k; ring
  have ymax : Y ≤ 3.75*k := by
    apply (div_le_iff₀ hw).mpr
    convert yh using 1; unfold k; ring
  have ds : d^2 = 2.25*k := by unfold d k; ring
  have dx : d*(1.499/(n:ℝ)) = 2.2485*k := by unfold d k; ring
  have kp : 0 ≤ k := by unfold k; positivity
  have low : 0.64*k ≤ Z-c*B := by
    linarith only [l,ymin,ds,mul_le_mul_of_nonneg_left mx pc,sq_nonneg (c-d),kp]
  have high : Z-c*B ≤ 1.043*k := by
    linarith only [u',ymax,ds,dx,mul_le_mul_of_nonneg_left xmin pd,kp]
  have eq : c*A*B = Q*B := by rw [ac]
  refine ⟨al,?_,?_⟩
  · linarith only [eq,mul_le_mul_of_nonneg_left low pa.le]
  · linarith only [eq,mul_le_mul_of_nonneg_left high pa.le]

end FineEnvelope
end KimPark.Increment
