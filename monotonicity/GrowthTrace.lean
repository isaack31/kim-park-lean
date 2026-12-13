import GrowthCut
import GrowthDet

/-! Scale two neighboring contour coefficients by the same mass.
The factor between their densities is exactly 1 - u. -/
noncomputable section
namespace KimPark.Increment
open Real MeasureTheory Set KimPark.Sharp
set_option maxHeartbeats 1300000

theorem jump_envelope {a b : ℕ → ℝ} {J K : ℝ → ℝ}
    (s : Continuation a J) (t : Continuation b K)
    (bound : ∀ δ ∈ Ioc (0:ℝ) 0.018, JumpBounds δ (J δ) (K δ)) (n : ℕ) :
    Envelope n (density J n) (density K n) := by
  refine ⟨contDensity n s.regular,contDensity n t.regular,?_,?_,?_,?_⟩
  all_goals
    intro x hx
    have d := bound x ⟨hx.1,hx.2.le⟩
    have p := hx.1
    unfold density
  · unfold weight
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right d.lo (by positivity)
  · unfold weight
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right d.hi (by positivity)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right d.low (by positivity)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right d.high (by positivity)

lemma next_density {a : ℕ → ℝ} {J : ℝ → ℝ} (s : Continuation a J)
    (n : ℕ) (W : ℝ) :
    av W (density J (n+1)) = av W (density J n) - av W (fun x => density J n x * u x) := by
  have cr := contDensity n s.regular
  rw [← av_sub W cr (cr.mul u_cont)]
  congr 1
  funext x
  by_cases h : 1+x = 0
  · simp [density,u,h]
  · unfold density u
    rw [pow_succ (1+x) (n+1)]
    field_simp
    ring

def normalized (W a : ℝ) := a*π/W

lemma contour_cost {n j : ℕ} (hn : 2200 ≤ n) (hj : n ≤ j) :
    (3/1.018^j)*π/area (weight n) ≤ (1/(n:ℝ)^2)/1000 := by
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw := mass_pos hn
  have h : 4000*(n:ℝ)^4 < (1.018:ℝ)^j :=
    (outer_growth hn).trans_le (pow_le_pow_right₀ (by norm_num) hj)
  rw [div_le_iff₀ hw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_lower hn) (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_left pi_lt_four.le (by positivity)) ?_
  field_simp
  linarith [pow_pos pn 4]

lemma trace_approx {n j : ℕ} {a : ℕ → ℝ} {J : ℝ → ℝ} (s : Continuation a J)
    (hn : 2200 ≤ n) (hj : n ≤ j) :
    |normalized (area (weight n)) (a j) - av (area (weight n)) (density J j)|
      ≤ (1/(n:ℝ)^2)/1000 := by
  have hw := mass_pos hn
  have e : normalized (area (weight n)) (a j) - av (area (weight n)) (density J j) =
      (a j - area (density J j)/π)*π/area (weight n) := by
    unfold normalized av
    rw [sub_mul, div_mul_cancel₀ _ pi_pos.ne',sub_div]
  rw [e,abs_div,abs_mul,abs_of_pos hw,abs_of_pos pi_pos]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (two_sided s j)
    pi_pos.le) hw.le).trans (contour_cost hn hj)

theorem MomentBounds.transfer {A Q B Z k a c v w C : ℝ}
    (h : MomentBounds A Q B Z k) (hk : 0 < k) (hk' : k ≤ 1) (hc : 2 ≤ C) (hc' : C ≤ 2.33)
    (e₀ : |a-A| ≤ k/1000) (e₁ : |c-(A-Q)| ≤ k/1000)
    (e₂ : |v-B| ≤ k/1000) (e₃ : |w-(B-Z)| ≤ k/1000) :
    k/100 < C*c/(c+w) - C*a/(a+v) ∧ C*c/(c+w) - C*a/(a+v) < 20*k := by
  obtain ⟨al,au,ql,qu,bl,bu,zl,zu,d⟩ := h
  refine increment_of_moments hk hk' hc hc' d ?_ ?_ ?_ ?_ e₀ e₁ e₂ e₃ ?_ ?_
  all_goals try (rw [abs_le]; constructor <;> linarith)
  · obtain ⟨_,_⟩ := abs_le.mp e₀
    obtain ⟨_,_⟩ := abs_le.mp e₂
    constructor <;> linarith
  · obtain ⟨_,_⟩ := abs_le.mp e₁
    obtain ⟨_,_⟩ := abs_le.mp e₃
    constructor <;> linarith

def quotient (a b : ℕ → ℝ) (W C : ℝ) (i : ℕ) :=
  C*normalized W (a i)/(normalized W (a i)+normalized W (b i))

private theorem scale_gap {x a v C : ℝ} (px : 2200 ≤ x)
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

/-- The same four moments give the growth bound, a positive coefficient
lower bound and the approximation to the limiting ratio. -/
theorem trace_increment {n : ℕ} {C : ℝ} {a b : ℕ → ℝ} {J K : ℝ → ℝ}
    (s : Continuation a J) (t : Continuation b K)
    (bound : ∀ δ ∈ Ioc (0:ℝ) 0.018, JumpBounds δ (J δ) (K δ))
    (hn : 2200 ≤ n) (hc : 2 ≤ C) (hc' : C ≤ 2.33) :
    let W := area (weight n)
    let q := quotient a b W C
    (1/100 < (n:ℝ)^2*(q (n+1)-q n) ∧ (n:ℝ)^2*(q (n+1)-q n) < 20) ∧
    0.58 ≤ normalized W (a n) ∧ |q n-C| ≤ 10/(n:ℝ) := by
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ps : 1 ≤ (n:ℝ)^2 := one_le_pow₀ pn
  let W := area (weight n)
  obtain ⟨h,decay⟩ := (jump_envelope s t bound n).moments hn
  have s0 := trace_approx s hn le_rfl
  have t0 := trace_approx t hn le_rfl
  have s1 := trace_approx s hn (Nat.le_succ n)
  have t1 := trace_approx t hn (Nat.le_succ n)
  rw [next_density s n] at s1
  rw [next_density t n] at t1
  have kp : 0 < 1/(n:ℝ)^2 := one_div_pos.mpr (by linarith)
  have ku : 1/(n:ℝ)^2 ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) ps |>.trans (by norm_num)
  have H := h.transfer kp ku hc hc' s0 s1 t0 t1
  have hn' : 2200 ≤ (n:ℝ) := by exact_mod_cast hn
  have lo : 0.58 ≤ normalized W (a n) := by
    linarith only [h.alo,ku,(abs_le.mp s0).1]
  have v : |normalized W (b n)| ≤ 2/(n:ℝ) := by
    have e : 1/(n:ℝ)^2/1000 ≤ 0.001/(n:ℝ) := by field_simp; linarith
    have m := abs_sub_abs_le_abs_sub (normalized W (b n)) (av W (density K n))
    rw [abs_of_nonneg h.blo] at m
    refine le_trans (b := 0.001/(n:ℝ)+1.4/(n:ℝ)) ?_ ?_
    · linarith only [m,t0,e,decay]
    · field_simp
      norm_num
  refine ⟨?_,lo,scale_gap hn' lo v hc hc'⟩
  let q := quotient a b W C
  change 1/(n:ℝ)^2/100 < q (n+1)-q n ∧ q (n+1)-q n < 20*(1/(n:ℝ)^2) at H
  have p : 0 < (n:ℝ)^2 := by linarith
  change 1/100 < (n:ℝ)^2*(q (n+1)-q n) ∧ (n:ℝ)^2*(q (n+1)-q n) < 20
  rw [show 1/(n:ℝ)^2/100 = (1/100)/(n:ℝ)^2 by ring,
      show 20*(1/(n:ℝ)^2) = 20/(n:ℝ)^2 by ring,
      div_lt_iff₀ p, lt_div_iff₀ p] at H
  rwa [mul_comm]

end KimPark.Increment
