import GrowthAverage
import GrowthBeta
import GrowthCut

/-! The two densities give four moments. Positivity orders the three
small moments, so a single first-moment estimate bounds all of them. -/
noncomputable section
namespace KimPark.Increment
open Real Set

structure Envelope (n : ℕ) (f g : ℝ → ℝ) : Prop where
  cf : Reg f
  cg : Reg g
  bounds : ∀ x ∈ Ioo (0:ℝ) 0.018, JumpBounds (u x) (weight n x) (f x) (g x)

structure MomentBounds (n : ℕ) (A Q B Z : ℝ) : Prop where
  alo : 0.686 ≤ A
  ahi : A ≤ 0.763
  zlo : 0 ≤ Z
  zhi : Z ≤ B
  bq : B ≤ Q
  qhi : Q ≤ 1.2/(n:ℝ)

lemma weight_pos {x : ℝ} (n : ℕ) (hx : x ∈ Ioo (0:ℝ) 0.018) : 0 < weight n x := by
  have := hx.1
  unfold weight
  positivity

theorem Envelope.moments {n : ℕ} {f g : ℝ → ℝ} (e : Envelope n f g) (hn : 2200 ≤ n) :
    let W := area (weight n)
    MomentBounds n (av W f) (av W (fun x => f x*u x))
      (av W g) (av W (fun x => g x*u x)) := by
  have hw := mass_pos hn
  have cw := weight_cont n
  have cq := e.cf.mul u_cont
  have cz := e.cg.mul u_cont
  have fp (x) (hx : x ∈ Ioo (0:ℝ) 0.018) : 0 ≤ f x :=
    le_trans (mul_nonneg (by norm_num) (weight_pos n hx).le) (e.bounds x hx).lo
  have gp (x) (hx : x ∈ Ioo (0:ℝ) 0.018) : 0 ≤ g x :=
    le_trans (mul_nonneg (mul_nonneg (by norm_num) (u_range hx).1) (fp x hx)) (e.bounds x hx).low
  constructor
  · simpa only [av_self hw,mul_one] using av_lower hw cw e.cf 0.686 (fun x hx => (e.bounds x hx).lo)
  · simpa only [av_self hw,mul_one] using av_dominates hw e.cf cw 0.763 (fun x hx => (e.bounds x hx).hi)
  · exact av_nonneg hw cz (fun x hx => mul_nonneg (gp x hx) (u_range hx).1)
  · exact av_mono hw cz e.cg (fun x hx =>
      mul_le_of_le_one_right (gp x hx) ((u_range hx).2.trans (by norm_num)))
  · apply av_mono hw e.cg cq
    intro x hx
    linarith only [(e.bounds x hx).high,mul_nonneg (fp x hx) (u_range hx).1]
  · have mx := (div_le_iff₀ hw).mpr (beta_bounds hn).2.1
    refine (av_dominates hw cq (cw.mul u_cont) 0.763 ?_).trans ?_
    · exact fun x hx => (mul_le_mul_of_nonneg_right (e.bounds x hx).hi
        (u_range hx).1).trans_eq (mul_assoc _ _ _)
    · refine (mul_le_mul_of_nonneg_left mx (by norm_num)).trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end KimPark.Increment
