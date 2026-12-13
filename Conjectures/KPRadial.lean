import Conjectures.KPContinuation
import Conjectures.KPOblique

/-! Reduction to positive coefficient expansions and radial inequalities.
No roots, holomorphic extensions, or signs at non-real arguments occur in
the numerical bounds. The index (n,j) records z^(n+1) exp(j y). -/
noncomputable section
namespace KimPark.Sharp
open Real Set
set_option maxHeartbeats 1500000

def excess (x : ℝ) := exp x - 1
theorem excess_range {x : ℝ} (h : x ∈ Icc 0 width) :
    0 ≤ excess x ∧ excess x ≤ 0.018 := by
  unfold excess
  exact ⟨sub_nonneg.mpr (one_le_exp h.1),by linarith [exp_le_exp.mpr h.2, exp_width]⟩

/-- Only the positive coefficients and their real moments are constrained.
W and V account for the additional powers of z above the linear term. -/
structure Radial (t : Weights) (a η δ : ℝ) : Prop where
  size : t.M ≤ η + 0.77*δ
  slope : t.d₁*(1+η-a) ≤ 1 + 1.11*δ
  minimum : a ≤ t.M
  strict : t.M = a → a = η ∧ δ = 0
  leading : -0.65 ≤ a → ∃ l, HasSum (fun i => t.p i * bottomWeight i) l ∧ 0 < l
  pair : η-0.021 ≤ a → ∃ l, HasSum (fun i => t.p i * firstTwo i) l ∧ 0.2 ≤ l
  near : η-0.09 ≤ a → 0 < t.d₁ ∧ 0 < t.d₂ ∧ t.d₃ ≤ 11*t.d₁ ∧ t.d₄ ≤ 16*t.d₂ ∧
    ∃ V, HasSum (fun i => t.p i*i.2*i.1) V ∧ V ≤ 0.2*t.d₁
  edge : a = η → 1+δ ≤ t.d₁ ∧ t.d₂ ≤ 3 ∧ t.d₃ ≤ 3.53*t.d₂ ∧
    (∃ W, HasSum (fun i => t.p i*i.1) W ∧ W ≤ 0.16) ∧
    (∃ l, HasSum (fun i => if i.1 = 0 then t.p i*(i.2:ℝ)^2 else 0) l ∧ 0.957*t.d₂ ≤ l)
  steep : 1 ≤ t.d₁ → 2.2*(η-a) ≤ 1.11*δ ∧ 2.2 ≤ t.d₂ ∧ t.d₂ ≤ 3 ∧
    0.55*δ-1.11*δ*(η-a) ≤ t.M-a ∧ t.M-a ≤ 0.77*δ

structure Bounds (m : ℕ) (r η : ℝ) : Prop where
  low : 0.59 ≤ η
  high : η ≤ 0.622
  rows : ∀ w ∈ upper, ∀ a : ℝ, a ≤ η →
    ∃ t : Spectrum (Phi m r w) a w.im, Radial t.toWeights a η (excess w.re)

namespace Bounds
variable {m : ℕ} {r η : ℝ} (b : Bounds m r η)
include b

lemma slope {w : ℂ} (h : w ∈ upper) (y : ℂ) (hy : y.re ≤ η) :
    ‖deriv (Phi m r w) y‖ * (1+η-y.re) ≤ 1+1.11*excess w.re := by
  obtain ⟨t,u⟩ := b.rows w h y.re hy
  exact (mul_le_mul_of_nonneg_right (t.slope rfl) (by linarith : 0 ≤ 1+η-y.re)).trans u.slope

lemma inner : ∀ w ∈ upper, w.re = 0 → ∀ y : ℂ, y.re ≤ η → ‖deriv (Phi m r w) y‖ ≤ 1 := by
  intro w h e y hy
  have t := b.slope h y hy
  simp [excess,e] at t
  exact (le_mul_of_one_le_right (norm_nonneg _) (by linarith)).trans t

lemma real_fixed {w y : ℂ} (h : w ∈ upper) (ax : w.im = 0) (hy : y.re ≤ η)
    (j : y.im = 0) (f : Phi m r w y = y) : y.re = η ∧ excess w.re = 0 := by
  obtain ⟨t,u⟩ := b.rows w h y.re hy
  apply u.strict
  have e := t.realPart (y := y) rfl
  simp only [phase,j,ax,mul_zero,add_zero,cos_zero,mul_one,f] at e
  exact t.mass.unique e

lemma sector (c : Circle m r η) (w : ℂ) (h : w ∈ upper) :
    Sector (Phi m r w) η w.im := by
  have u := (excess_range h.1).2
  refine ⟨b.low,b.high,h.2.1,?_,?_,?_,?_,?_,?_⟩
  · intro y
    exact (Phi_analytic m c.positive.le c.small (upper_band h) y).differentiableAt.comp y
      ((differentiableAt_const w).prodMk differentiableAt_id)
  · intro y hy
    obtain ⟨t,d⟩ := b.rows w h y.re hy
    exact (t.size rfl).trans (by linarith [d.size])
  · intro y hy
    linarith [b.slope h y hy]
  · intro y lo hi p q ang
    obtain ⟨t,d⟩ := b.rows w h y.re hi
    obtain ⟨l,hl,k⟩ := d.pair lo
    have e := t.deficit (y := y) (ε := 0.2) rfl hl (by
      intro v a c'
      linarith [angle_large (ang.trans a) (show v ≤ π+0.36 by linarith [h.2.2])]) p
    linarith [d.size]
  · intro y lo hi p q ang pos
    obtain ⟨t,d⟩ := b.rows w h y.re hi
    obtain ⟨p1,p2,hi3,hi4,v,hv,bv⟩ := d.near lo
    exact t.turn rfl h.2.1 ang p q pos p1 p2 hi3 hi4 hv bv
  · intro y ax hy j f
    exact (b.real_fixed h ax hy j f).1

lemma right {w y : ℂ} (h : w ∈ upper) (e : y.re = η)
    (p : 0 < y.im) (n : ‖y‖ ≤ η+0.014) (re : (Phi m r w y).re = η) :
    y.im < (Phi m r w y).im := by
  obtain ⟨t,d⟩ := b.rows w h y.re e.le
  obtain ⟨lo,hi⟩ := excess_range h.1
  have b2 : y.im^2 ≤ 0.018 := by
    linarith only [b.high,im_sq_bound (by linarith [b.low]) e.ge n]
  have angle : w.im ≤ 0.5 := by
    by_contra! a
    obtain ⟨l,hl,k⟩ := d.pair (by linarith)
    have cap : y.im ≤ 0.36 := le_of_sq_le_sq (b2.trans (by norm_num)) (by norm_num)
    have t1 := t.deficit (y := y) (ε := 0.1) rfl hl (by
      intro v a' c'
      linarith [angle_half (a.le.trans a') (show v ≤ π+0.36 by linarith [h.2.2])]) p.le
    linarith [d.size]
  obtain ⟨h1,h2,h3,⟨W,hw,bw⟩,l,hl,bl⟩ := d.edge e
  obtain ⟨_,p2,_,h4,_⟩ := d.near (by linarith)
  have realPart := t.wallRe (y := y) rfl h.2.1 angle p.le b2 p2 h4 hl bl
  have imagPart := t.wallIm (y := y) rfl h.2.1 angle p.le b2 (by linarith [b.low,d.minimum])
    (by have g := d.slope; rw [show 1+η-y.re = 1 by linarith] at g; linarith) h2 hw bw
  have de : 0 < excess w.re := by linarith [d.size,mul_pos (sq_pos_of_pos p) p2]
  apply wall_excess de p h3 (by linarith [d.size])
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) p.le) imagPart

lemma strip (c : Circle m r η) : StripMap (Phi m r) η := by
  refine ⟨fun _ h => Phi_analytic m c.positive.le c.small h,fun w _ => Phi_reflect m r w,
    b.sector c,?_,fun _ h _ _ _ _ e p n re => b.right h e p n re⟩
  intro w h p q y hy a
  obtain ⟨t,u⟩ := b.rows w h y.re hy.2.1
  obtain ⟨l,hl,pl⟩ := u.leading (by linarith [(abs_le.mp (Complex.abs_re_le_norm y)).1,hy.1])
  exact t.bottom rfl a p q hl pl

end Bounds
end KimPark.Sharp
