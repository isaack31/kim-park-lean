import GrowthBase

/-! Exact first and second moments of the truncated beta density. -/
noncomputable section
namespace KimPark.Increment
open Real MeasureTheory Set
set_option maxHeartbeats 900000

private theorem edge_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t * weight n t)
      (1.5 * weight n x - ((n:ℝ)+1) * (weight n x * u x)) x := by
  have num : HasDerivAt (fun t : ℝ => t * √t) (1.5 * √x) x := by
    convert (hasDerivAt_id' x).mul (Real.hasDerivAt_sqrt hx.ne') using 1
    have hp := Real.sqrt_pos.2 hx
    field_simp
    nlinarith [Real.sq_sqrt hx.le]
  have den := ((hasDerivAt_id' x).const_add (1:ℝ)).pow (n+1)
  have q := num.div den (by change (1+x)^(n+1) ≠ 0; positivity)
  simp only [Pi.div_def, Pi.pow_def, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at q
  simp only [weight, u, ← mul_div_assoc]
  convert q using 1
  rw [pow_succ]
  field_simp

private theorem edge_deriv₂ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t * weight n t * u t)
      (2.5 * (weight n x * u x) - ((n:ℝ)+2) * (weight n x * (u x)^2)) x := by
  have hu : HasDerivAt u (1/(1+x)^2) x := by
    convert (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add (1:ℝ))
      (by change 1+x ≠ 0; positivity) using 1
    ring
  convert (edge_deriv n hx).mul hu using 1
  unfold u
  field_simp
  ring

private theorem beta_piece {F f g : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn F (Icc 0 0.018)) (hz : F 0 = 0)
    (hf : ContinuousOn f (Icc 0 0.018)) (hg : ContinuousOn g (Icc 0 0.018))
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt F (a * f x - b * g x) x) :
    a * area f - b * area g = F 0.018 := by
  have le : (0:ℝ) ≤ 0.018 := by norm_num
  have h₁ : IntervalIntegrable (fun x => a * f x) volume 0 0.018 :=
    (continuousOn_const.mul hf).intervalIntegrable_of_Icc le
  have h₂ : IntervalIntegrable (fun x => b * g x) volume 0 0.018 :=
    (continuousOn_const.mul hg).intervalIntegrable_of_Icc le
  have t := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le le hc
    (fun x hx => hd x hx.1) (h₁.sub h₂)
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hz, sub_zero] at t
  exact t

private theorem truncated_moments (n : ℕ) :
    let W := area (weight n)
    let X := area (fun x => weight n x * u x)
    let Y := area (fun x => weight n x * (u x)^2)
    let e := 0.018 * weight n 0.018
    1.5 * W - ((n:ℝ)+1) * X = e ∧
    2.5 * X - ((n:ℝ)+2) * Y = e * u 0.018 := by
  have pos (x : ℝ) (hx : x ∈ Icc (0:ℝ) 0.018) : 1 + x ≠ 0 := by
    have := hx.1
    positivity
  have hw := weight_cont n
  have hu : ContinuousOn u (Icc 0 0.018) :=
    continuousOn_id.div (continuousOn_const.add continuousOn_id) pos
  have he := continuousOn_id.mul hw
  exact ⟨beta_piece he (by simp) hw (hw.mul hu) (fun _ hx => edge_deriv n hx),
    beta_piece (he.mul hu) (by simp) (hw.mul hu) (hw.mul (hu.pow 2)) (fun _ hx => edge_deriv₂ n hx)⟩

private theorem beta_error {n : ℕ} (hn : 2300 ≤ n) :
    (n:ℝ) * (0.018 * weight n 0.018) ≤ 0.0001 * area (weight n) := by
  have h : (2300:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have edge : 0.018 * weight n 0.018 ≤ 1 / (1.018:ℝ)^n := by
    rw [weight, pow_succ, show (1:ℝ)+0.018 = 1.018 by norm_num]
    field_simp
    linarith [show √(0.018:ℝ) ≤ 1 from Real.sqrt_le_one.mpr (by norm_num)]
  refine (mul_le_mul_of_nonneg_left edge p.le).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (mass_lower hn) (by norm_num : (0:ℝ) ≤ 0.0001)))
  field_simp
  have a : (n:ℝ)^3 ≤ (n:ℝ)^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith [outer_growth hn, show 0 < (n:ℝ)^3 by positivity]

private theorem beta_algebra {n W X Y e d : ℝ} (hn : 2300 ≤ n) (hw : 0 < W)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hle : d ≤ e) (hsmall : n * e ≤ 0.0001 * W)
    (hx : 1.5 * W - (n+1)*X = e) (hy : 2.5 * X - (n+2)*Y = d) :
    X ≤ 1.5/n*W ∧ Y ≤ 3.75/n^2*W ∧ 1.49/n^2*W ≤ Y - X^2/W := by
  have pn : 0 < n := by linarith
  have es : e ≤ 0.0001 * W := by nlinarith
  have ds : n*d ≤ 0.0001 * W :=
    (mul_le_mul_of_nonneg_left hle pn.le).trans hsmall
  have px : 0 ≤ X := nonneg_of_mul_nonneg_right
    (show 0 ≤ (n+1)*X by linarith) (by linarith : 0 < n+1)
  have xu : n * X ≤ 1.5 * W := by linarith
  have xl : 1.499 * W ≤ n * X := by
    linarith [mul_le_mul_of_nonneg_right hn px]
  have hy' : 2.5 * (n * X) - (n+2)*(n * Y) = n*d := by
    linear_combination n * hy
  have py : 0 ≤ n * Y := nonneg_of_mul_nonneg_right
    (show 0 ≤ (n+2)*(n*Y) by linarith) (by linarith : 0 < n+2)
  have yu : n^2 * Y ≤ 3.75 * W := by
    linarith [mul_nonneg pn.le hd]
  have yl : 3.74 * W ≤ n^2 * Y := by
    linarith [mul_le_mul_of_nonneg_right hn py]
  have sq : (n * X)^2 ≤ (1.5 * W)^2 :=
    pow_le_pow_left₀ (mul_nonneg pn.le px) xu 2
  constructor
  · field_simp
    linarith
  constructor
  · field_simp
    linarith
  · field_simp
    linarith [mul_le_mul_of_nonneg_right yl hw.le]

theorem beta_bounds {n : ℕ} (hn : 2300 ≤ n) :
    let W := area (weight n)
    let X := area (fun x => weight n x * u x)
    let Y := area (fun x => weight n x * (u x)^2)
    X ≤ (1.5/(n:ℝ))*W ∧ Y ≤ (3.75/(n:ℝ)^2)*W ∧
      (1.49/(n:ℝ)^2)*W ≤ Y - X^2/W := by
  have h : (2300:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have hw : 0 < area (weight n) := lt_of_lt_of_le (by positivity) (mass_lower hn)
  have he : 0 ≤ 0.018 * weight n 0.018 := by unfold weight; positivity
  have hu : u 0.018 ∈ Icc (0:ℝ) 1 := by norm_num [u]
  obtain ⟨hx,hy⟩ := truncated_moments n
  exact beta_algebra h hw he (mul_nonneg he hu.1) (mul_le_of_le_one_right he hu.2)
    (beta_error hn) hx hy

end KimPark.Increment
