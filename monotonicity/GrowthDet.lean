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

lemma weighted (W : ℝ) (hw : 0 < W) (c : ℝ) :
    0.2006 * av W (fun x => weight n x*(u x)^2 - 2*c*(weight n x*u x) - (-(c^2))*weight n x)
      - 0.0731 * av W (fun x => weight n x * (u x)^2) ≤
    av W (fun x => g x*u x) - c*av W g -
      (0.68*c)*(av W (fun x => f x*u x) - c*av W f) := by
  let w := weight n
  let y := fun x => w x*(u x)^2
  let v := fun x => y x - 2*c*(w x*u x) - (-(c^2))*w x
  have cw : Reg w := weight_cont n
  have cy : Reg y := cw.mul (u_cont.pow 2)
  have cv : Reg v := (cy.sub (continuousOn_const.mul (cw.mul u_cont))).sub
    (continuousOn_const.mul cw)
  have cl : Reg (fun x => 0.2006*v x - 0.0731*y x) :=
    (continuousOn_const.mul cv).sub (continuousOn_const.mul cy)
  have ca : Reg (fun x => g x*u x - c*g x) :=
    (e.cg.mul u_cont).sub (continuousOn_const.mul e.cg)
  have cb : Reg (fun x => f x*u x - c*f x) :=
    (e.cf.mul u_cont).sub (continuousOn_const.mul e.cf)
  have cr : Reg (fun x => g x*u x - c*g x - (0.68*c)*(f x*u x - c*f x)) :=
    ca.sub (continuousOn_const.mul cb)
  have z := av_mono hw cl cr (fun x hx =>
    weighted_minorant c (by have p := hx.1; unfold w weight; positivity)
      (e.lo x hx) (e.hi x hx) (e.low x hx) (e.high x hx))
  rw [av_sub _ (continuousOn_const.mul cv) (continuousOn_const.mul cy),
    av_sub _ ca (continuousOn_const.mul cb),av_scale,av_scale,av_scale,
    av_sub _ (e.cg.mul u_cont) (continuousOn_const.mul e.cg),
    av_sub _ (e.cf.mul u_cont) (continuousOn_const.mul e.cf),av_scale,av_scale] at z
  exact z

theorem moments (hn : 2300 ≤ n) :
    let W := area (weight n)
    MomentBounds (av W f) (av W (fun x => f x*u x))
      (av W g) (av W (fun x => g x*u x)) (1/(n:ℝ)^2) := by
  let w := weight n
  let W := area w
  let X := fun x => w x*u x
  let Y := fun x => w x*(u x)^2
  let A := av W f
  let Q := av W (fun x => f x*u x)
  let B := av W g
  let Z := av W (fun x => g x*u x)
  let k := 1/(n:ℝ)^2
  have hn' : 2300 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by linarith
  have kp : 0 < k := by unfold k; positivity
  have hw : 0 < W := mass_pos hn
  have cw : Reg w := weight_cont n
  have cx : Reg X := cw.mul u_cont
  have cy : Reg Y := cw.mul (u_cont.pow 2)
  have cq := e.cf.mul u_cont
  have cz := e.cg.mul u_cont
  obtain ⟨hx,hy,hv⟩ := beta_bounds hn
  have Xup : av W X ≤ 0.001 := by
    refine le_trans ((div_le_iff₀ hw).mpr hx) ?_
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
  have qh : Q ≤ 0.001 := by
    have q : Q ≤ 0.86 * av W X := av_dominates hw cq cx 0.86 (by
      intro x hx
      exact (mul_le_mul_of_nonneg_right (e.hi x hx) (u_range hx).1).trans_eq
        (mul_assoc _ _ _))
    linarith
  have bl : 0 ≤ B := av_nonneg hw e.cg (fun _ hx => e.gnn hx)
  have bh : B ≤ 0.002 := by
    have b : B ≤ 1.02*Q := av_dominates hw e.cg cq 1.02 (by
      intro x hx
      linarith only [e.high x hx])
    linarith
  have zl : 0 ≤ Z := av_nonneg hw cz (fun _ hx => mul_nonneg (e.gnn hx) (u_range hx).1)
  have zh : Z ≤ B := av_mono hw cz e.cg (fun _ hx =>
    mul_le_of_le_one_right (e.gnn hx) ((u_range hx).2.trans (by norm_num)))
  refine ⟨al,ah,ql,qh,bl,bh,zl,zh,?_,?_⟩
  · let c := Q/A
    have vv : 1.49*k*W ≤ area Y - (area X)^2 / W := by
      convert hv using 1
      unfold k
      ring
    have l := centered_lower hw cw vv c
    have h := e.weighted W hw c
    have ac : c*A = Q := div_mul_cancel₀ _ (by linarith)
    have t : 0.024*k ≤ Z-c*B := by
      change _ ≤ Z-c*B - (0.68*c)*(Q-c*A) at h
      rw [ac,sub_self,mul_zero,sub_zero] at h
      linarith only [l,h,Yup,kp]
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
