import GrowthAverage
import GrowthBeta

/-! A determinant at consecutive orders for two densities on the *truncated*
interval. No probability measure outside the analytic continuation is used. -/
noncomputable section
namespace KimPark.Increment
open Real MeasureTheory Set KimPark.Sharp
set_option maxHeartbeats 1500000

structure Envelope (n : ℕ) (f g : ℝ → ℝ) : Prop where
  cf : Reg f
  cg : Reg g
  lo : ∀ x ∈ Ioo (0:ℝ) 0.018, 0.59*weight n x ≤ f x
  hi : ∀ x ∈ Ioo (0:ℝ) 0.018, f x ≤ 0.86*weight n x
  low : ∀ x ∈ Ioo (0:ℝ) 0.018, 0.34*u x*f x ≤ g x
  high : ∀ x ∈ Ioo (0:ℝ) 0.018, g x ≤ 1.02*u x*f x

structure MomentBounds (A Q B Z k : ℝ) : Prop where
  alo : 0.59 ≤ A
  ahi : A ≤ 0.86
  qlo : 0 ≤ Q
  qhi : Q ≤ 0.001
  blo : 0 ≤ B
  bhi : B ≤ 0.002
  zlo : 0 ≤ Z
  zhi : Z ≤ B
  det : 0.014*k < A*Z-Q*B ∧ A*Z-Q*B < 2.83*k

namespace Envelope
variable {n : ℕ} {f g : ℝ → ℝ} (e : Envelope n f g)
include e

lemma fpos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 0.018) : 0 < f x := by
  have p := hx.1
  refine lt_of_lt_of_le ?_ (e.lo x hx)
  unfold weight
  positivity

lemma gnn {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 0.018) : 0 ≤ g x := by
  have a := (u_range hx).1
  have b := e.fpos hx
  exact le_trans (by positivity) (e.low x hx)

/-- Work with the two raw moments. The weight vanishes at zero, so
the pointwise inequality is multiplied through before integration. -/
lemma weighted (hw : 0 < area (weight n)) (c : ℝ) :
    let W := area (weight n)
    0.1275 * av W (fun x => weight n x * (u x)^2) -
      (0.4012*c*av W (fun x => weight n x*u x) - 0.2006*c^2) ≤
    av W (fun x => g x*u x) - c*av W g -
      (0.68*c)*(av W (fun x => f x*u x) - c*av W f) := by
  have cw := weight_cont n
  have cx := cw.mul u_cont
  have cy := cw.mul (u_cont.pow 2)
  have cv : Reg (fun x => 0.4012*c*(weight n x*u x) - 0.2006*c^2*weight n x) :=
    (continuousOn_const.mul cx).sub (continuousOn_const.mul cw)
  have ca : Reg (fun x => g x*u x - c*g x) :=
    (e.cg.mul u_cont).sub (continuousOn_const.mul e.cg)
  have cb : Reg (fun x => f x*u x - c*f x) :=
    (e.cf.mul u_cont).sub (continuousOn_const.mul e.cf)
  have h := av_mono hw
    ((continuousOn_const (c := (0.1275:ℝ))).mul cy |>.sub cv)
    (ca.sub (continuousOn_const (c := 0.68*c) |>.mul cb)) (fun x hx =>
      weighted_minorant c (by have p := hx.1; unfold weight; positivity)
        (e.lo x hx) (e.hi x hx) (e.low x hx) (e.high x hx))
  rw [av_sub _ (continuousOn_const.mul cy) cv,
      av_sub _ (continuousOn_const.mul cx) (continuousOn_const.mul cw),
      av_sub _ ca (continuousOn_const.mul cb),av_scale,av_scale,av_scale,av_self hw,mul_one,
      av_scale,av_sub _ (e.cg.mul u_cont) (continuousOn_const.mul e.cg),
      av_sub _ (e.cf.mul u_cont) (continuousOn_const.mul e.cf),av_scale,av_scale] at h
  exact h

theorem moments (hn : 2200 ≤ n) :
    let W := area (weight n)
    MomentBounds (av W f) (av W (fun x => f x*u x))
      (av W g) (av W (fun x => g x*u x)) (1/(n:ℝ)^2) ∧
      av W g ≤ 1.4/(n:ℝ) := by
  let w := weight n
  let W := area w
  let X := fun x => w x*u x
  let Y := fun x => w x*(u x)^2
  let A := av W f
  let Q := av W (fun x => f x*u x)
  let B := av W g
  let Z := av W (fun x => g x*u x)
  let k := 1/(n:ℝ)^2
  have hn' : 2200 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by linarith
  have kp : 0 < k := by unfold k; positivity
  have hw : 0 < W := mass_pos hn
  have cw : Reg w := weight_cont n
  have cx : Reg X := cw.mul u_cont
  have cy : Reg Y := cw.mul (u_cont.pow 2)
  have cq := e.cf.mul u_cont
  have cz := e.cg.mul u_cont
  obtain ⟨_,hx,hy,hyl⟩ := beta_bounds hn
  have mx : av W X ≤ 1.5/(n:ℝ) := (div_le_iff₀ hw).mpr hx
  have Xup : av W X ≤ 0.001 := by
    refine le_trans mx ?_
    rw [div_le_iff₀ pn]
    linarith
  have Yup : av W Y ≤ 3.75*k := by
    apply (div_le_iff₀ hw).mpr
    convert hy using 1
    unfold k
    ring
  have al : 0.59 ≤ A := by
    simpa only [show av W w = 1 from av_self hw,mul_one] using av_lower hw cw e.cf 0.59 e.lo
  have ah : A ≤ 0.86 := by
    simpa only [show av W w = 1 from av_self hw,mul_one] using av_dominates hw e.cf cw 0.86 e.hi
  have ql : 0 ≤ Q := av_nonneg hw cq (fun _ hx => mul_nonneg (e.fpos hx).le (u_range hx).1)
  have q : Q ≤ 0.86 * av W X := av_dominates hw cq cx 0.86 (by
    intro x hx
    exact (mul_le_mul_of_nonneg_right (e.hi x hx) (u_range hx).1).trans_eq
      (mul_assoc _ _ _))
  have bl : 0 ≤ B := av_nonneg hw e.cg (fun _ hx => e.gnn hx)
  have b : B ≤ 1.02*Q := av_dominates hw e.cg cq 1.02 (by
    intro x hx
    linarith only [e.high x hx])
  have decay : B ≤ 1.4/(n:ℝ) := by
    refine le_trans (b := 1.02*(0.86*(1.5/(n:ℝ)))) (by linarith only [b,q,mx]) ?_
    field_simp
    norm_num
  have zl : 0 ≤ Z := av_nonneg hw cz (fun _ hx => mul_nonneg (e.gnn hx) (u_range hx).1)
  have zh : Z ≤ B := av_mono hw cz e.cg (fun _ hx =>
    mul_le_of_le_one_right (e.gnn hx) ((u_range hx).2.trans (by norm_num)))
  refine ⟨⟨al,ah,ql,by linarith,bl,by linarith,zl,zh,?_,?_⟩,decay⟩
  · let c := Q/A
    have cp : 0 ≤ c := div_nonneg ql (by linarith)
    have ac : c*A = Q := div_mul_cancel₀ _ (by linarith)
    have ylo : 3.74*k ≤ av W Y := by
      apply (le_div_iff₀ hw).mpr
      convert hyl using 1
      unfold k
      ring
    have h := e.weighted hw c
    change 0.1275 * av W Y - (0.4012*c*av W X - 0.2006*c^2) ≤
      Z-c*B - (0.68*c)*(Q-c*A) at h
    rw [ac,sub_self,mul_zero,sub_zero] at h
    have t : 0.024*k ≤ Z-c*B := by
      have sq : 0 ≤ c^2 - 2*c*(1.5/(n:ℝ)) + 2.25*k := by
        convert sq_nonneg (c-1.5/(n:ℝ)) using 1
        unfold k
        ring
      linarith only [h, ylo, mul_le_mul_of_nonneg_left mx cp, sq, kp]
    change 0.014*k < A*Z-Q*B
    linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ A by linarith),
      mul_le_mul_of_nonneg_right al kp.le,congrArg (fun x => x*B) ac,kp]
  · have t : Z ≤ (0.86*1.02)*av W Y := by
      apply av_dominates hw cz cy
      intro x hx
      have p := (u_range hx).1
      have z := mul_le_mul_of_nonneg_right (e.high x hx) p
      have d := mul_le_mul_of_nonneg_right (e.hi x hx) (sq_nonneg (u x))
      unfold Y w
      linarith only [z,d]
    change A*Z-Q*B < 2.83*k
    linarith only [mul_nonneg ql bl, mul_le_mul_of_nonneg_right ah zl,t,Yup,kp]

end Envelope
end KimPark.Increment
