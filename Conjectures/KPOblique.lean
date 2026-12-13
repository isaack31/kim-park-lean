import Conjectures.KPSpectrum

/-! Control of oblique arguments by moments at positive real arguments.
The phase error from z^(n+1) instead of z is bounded by nθ. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
set_option maxHeartbeats 1500000

lemma oblique {θ b : ℝ} (p : 0 ≤ θ) (q : θ ≤ 0.7) (h : 0 ≤ b) (i : Idx) :
    0.9*θ - (i.2:ℝ)^2*(θ*b^2/2) + i.2*((1-0.35*θ)*b) -
      (i.2:ℝ)^3*(b^3/6) - i.1*θ ≤ sin (phase i θ b) := by
  let v := (i.2:ℝ)*b
  have v0 : 0 ≤ v := by unfold v; positivity
  have cp := one_sub_sq_div_two_le_cos (x := θ)
  have cp' : 1-0.35*θ ≤ cos θ := by linarith only [cp,mul_le_mul_of_nonneg_left q p]
  have sp := sin_nonneg_of_nonneg_of_le_pi p (by linarith [pi_gt_three])
  have s₁ : 0.9*θ ≤ sin θ := by
    linarith only [p,sine_lower p,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p q 2) p]
  have r₁ : 0.9*θ-θ*v^2/2 ≤ sin θ * cos v := by
    linarith only [s₁,mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := v)) sp,
      mul_le_mul_of_nonneg_right (sin_le p) (sq_nonneg v)]
  have r₂ : (1-0.35*θ)*v - v^3/6 ≤ cos θ * sin v := by
    linarith only [mul_le_mul_of_nonneg_left (sine_lower v0) (show 0 ≤ cos θ by linarith),
      mul_le_mul_of_nonneg_right cp' v0,
      mul_le_mul_of_nonneg_right (cos_le_one θ) (show 0 ≤ v^3 by positivity)]
  rw [show phase i θ b = θ+v+i.1*θ by unfold phase v; ring]
  apply le_trans _ (sin_shift _ (by positivity : 0 ≤ (i.1:ℝ)*θ))
  rw [sin_add]
  unfold v at *
  linarith

namespace Spectrum
variable {f : ℂ → ℂ} {a θ : ℝ} (t : Spectrum f a θ) {y : ℂ}

lemma turn (e : y.re = a) (p : 0 ≤ θ) (q : θ < 0.7) (b : 0 ≤ y.im)
    (b2 : y.im^2 ≤ 0.123) (h : 0 < θ + y.im)
    (p1 : 0 < t.d₁) (p2 : 0 < t.d₂) (hi : t.d₃ ≤ 11*t.d₁) (hi' : t.d₄ ≤ 16*t.d₂)
    {w : ℝ} (hw : HasSum (fun i => t.p i*i.2*i.1) w) (bw : w ≤ 0.2*t.d₁) :
    0 < (deriv f y).im := by
  have S := ((((t.m1.mul_right (0.9*θ)).sub (t.m3.mul_right (θ*y.im^2/2))).add
    (t.m2.mul_right ((1-0.35*θ)*y.im))).sub (t.m4.mul_right (y.im^3/6))).sub (hw.mul_right θ)
  refine lt_of_lt_of_le ?_ (hasSum_le ?_ S (t.dImag e))
  · have u : 0.9*t.d₁-t.d₃*y.im^2/2-w > 0 := by
      linarith only [p1,bw,mul_le_mul_of_nonneg_right hi (sq_nonneg y.im),
        mul_le_mul_of_nonneg_right b2 p1.le]
    have v : (1-0.35*θ)*t.d₂-t.d₄*y.im^2/6 > 0 := by
      linarith only [p2,mul_le_mul_of_nonneg_right q.le p2.le,
        mul_le_mul_of_nonneg_right hi' (sq_nonneg y.im),
        mul_le_mul_of_nonneg_right b2 p2.le]
    rcases p.eq_or_lt with he|hp
    · have r : 0 < y.im := by linarith
      linarith only [mul_pos r v,mul_nonneg p u.le]
    · linarith only [mul_pos hp u,mul_nonneg b v.le]
  · intro i
    have z := t.nonneg i
    linear_combination (t.p i * (i.2:ℝ)) * oblique p q.le b i

lemma wallIm (e : y.re = a) (p : 0 ≤ θ) (q : θ ≤ 0.5) (b : 0 ≤ y.im)
    (b2 : y.im^2 ≤ 0.018) (l : 0.59 ≤ t.M) (h₁ : t.d₁ ≤ 1.02) (h₂ : t.d₂ ≤ 3)
    {w : ℝ} (hw : HasSum (fun i => t.p i*i.1) w) (bw : w ≤ 0.16) :
    y.im*(t.d₁-y.im^2*t.d₃/6) ≤ (f y).im := by
  have S := ((((t.mass.mul_right (0.9*θ)).sub (t.m2.mul_right (θ*y.im^2/2))).add
    (t.m1.mul_right ((1-0.35*θ)*y.im))).sub (t.m3.mul_right (y.im^3/6))).sub (hw.mul_right θ)
  refine le_trans ?_ (hasSum_le ?_ S (t.imagPart e))
  · have h : 0 ≤ 0.9*t.M-t.d₂*y.im^2/2-0.35*y.im*t.d₁-w := by
      have r : y.im ≤ 0.135 := le_of_sq_le_sq (b2.trans (by norm_num)) (by norm_num)
      linarith only [l,bw,b2,r,mul_le_mul_of_nonneg_right h₂ (sq_nonneg y.im),
        mul_le_mul_of_nonneg_left h₁ b]
    linarith [mul_nonneg p h]
  · intro i
    have z := t.nonneg i
    linear_combination t.p i * oblique p (by linarith) b i

lemma wallRe (e : y.re = a) (p : 0 ≤ θ) (q : θ ≤ 0.5) (b : 0 ≤ y.im)
    (b2 : y.im^2 ≤ 0.018) (d : 0 < t.d₂) (h : t.d₄ ≤ 16*t.d₂) {l : ℝ}
    (hl : HasSum (fun i => if i.1 = 0 then t.p i*(i.2:ℝ)^2 else 0) l)
    (bl : 0.957*t.d₂ ≤ l) : 0.93*y.im^2*t.d₂/2 ≤ t.M-(f y).re := by
  refine le_trans ?_ (hasSum_le ?_ ((hl.mul_right (y.im^2/2)).sub (t.m4.mul_right (y.im^4/24)))
    (t.mass.sub (t.realPart e)))
  · have hh : 0.93*t.d₂/2 ≤ l/2-t.d₄*y.im^2/24 := by
      linarith only [bl,d,mul_le_mul_of_nonneg_right h (sq_nonneg y.im),mul_le_mul_of_nonneg_right b2 d.le]
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg y.im)]
  · intro i
    have z := t.nonneg i
    split
    · rename_i h0
      simp only [phase,h0,Nat.cast_zero,zero_add,one_mul]
      linear_combination t.p i * shifted_deficit (show 0 ≤ (i.2:ℝ)*y.im by positivity) p q
    · have a4 : 0 ≤ t.p i*(i.2:ℝ)^4*(y.im^4/24) := by positivity
      linarith [mul_le_mul_of_nonneg_left (cos_le_one (phase i θ y.im)) z]

end Spectrum
end KimPark.Sharp
