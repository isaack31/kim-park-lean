import GrowthDet

/-! Scale two neighboring contour coefficients by the same mass.
The factor between their densities is exactly 1 - u. -/
noncomputable section
namespace KimPark.Increment
open Real MeasureTheory Set KimPark.Sharp
set_option maxHeartbeats 1300000

theorem jump_envelope {a b : ℕ → ℝ} {J K : ℝ → ℝ}
    (s : Continuation a J) (t : Continuation b K)
    (bound : ∀ δ ∈ Ioc (0:ℝ) 0.018, FineJump δ (J δ) (K δ)) (n : ℕ) :
    Envelope n (density J n) (density K n) := by
  refine ⟨contDensity n s.regular,contDensity n t.regular,fun x hx => ?_⟩
  have := hx.1
  exact (bound x ⟨hx.1,hx.2.le⟩).div (by positivity : 0 ≤ (1+x)^(n+1))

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

/-- At the first order, only the total masses are needed for convergence. -/
theorem MomentBounds.approx {n : ℕ} {A Q B Z a v C : ℝ} (h : MomentBounds n A Q B Z)
    (hn : 2200 ≤ n) (hc : 2 ≤ C) (hc' : C ≤ 2.33)
    (e₀ : |a-A| ≤ 1/(n:ℝ)^2/1000) (e₂ : |v-B| ≤ 1/(n:ℝ)^2/1000) :
    0.58 ≤ a ∧ |C*a/(a+v)-C| ≤ 10/(n:ℝ) := by
  have hn' : 2200 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn : (0:ℝ) < n := by linarith
  have err : 1/(n:ℝ)^2/1000 ≤ 0.001/(n:ℝ) := by field_simp; linarith
  have lo : 0.58 ≤ a := by
    have hu : 0.001/(n:ℝ) ≤ 0.001 := (div_le_iff₀ pn).mpr (by linarith)
    linarith only [hu,err,h.alo,(abs_le.mp e₀).1]
  refine ⟨lo,scale_gap hn' lo ?_ hc hc'⟩
  have m := abs_sub_abs_le_abs_sub v B
  rw [abs_of_nonneg (h.zlo.trans h.zhi)] at m
  have bound : 0.001/(n:ℝ)+1.2/(n:ℝ) ≤ 2/(n:ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) pn.le
  linarith only [m,e₂,err,h.bq,h.qhi,bound]

end KimPark.Increment
