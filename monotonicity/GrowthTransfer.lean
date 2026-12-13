import GrowthCovariance
import GrowthLip
import GrowthTail
import GBands

/-! Transfer from the jump densities to coefficients. The denominators
are estimated relative to the actual mean A, rather than its endpoints. -/
noncomputable section
namespace KimPark.Increment
open Real MeasureTheory Set KimPark.Sharp
set_option maxHeartbeats 2600000

private theorem fine_transfer {A Q B Z k a c v w C : ℝ}
    (h : MomentBounds A Q B Z k) (al : 0.686 ≤ A)
    (dl : 0.64*A*k ≤ A*Z-Q*B) (du : A*Z-Q*B ≤ 1.043*A*k)
    (hk : 0 < k) (hk' : k ≤ 0.000001) (hc : 2 ≤ C) (hc' : C ≤ 2.33)
    (e₀ : |a-A| ≤ k/1000) (e₁ : |c-(A-Q)| ≤ k/1000)
    (e₂ : |v-B| ≤ k/1000) (e₃ : |w-(B-Z)| ≤ k/1000) :
    25/42*k < C*c/(c+w) - C*a/(a+v) ∧ C*c/(c+w) - C*a/(a+v) < 480/133*k := by
  obtain ⟨_,au,ql,qu,bl,bu,zl,zu,_⟩ := h
  have p : 0 < A := by linarith
  have one : k ≤ 1 := by linarith
  obtain ⟨v₁,v₂⟩ := abs_le.mp (product_error one (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith) e₁ e₂)
  obtain ⟨w₁,w₂⟩ := abs_le.mp (product_error one (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith) e₀ e₃)
  have low : 0.6*A^2*k ≤ c*v-a*w := by
    have r : 0.6*A^2 ≤ 0.64*A-0.005 := by nlinarith
    linarith only [v₁,w₂,dl,mul_le_mul_of_nonneg_right r hk.le]
  have high : c*v-a*w ≤ 1.533*A^2*k := by
    have r : 1.043*A+0.005 ≤ 1.533*A^2 := by nlinarith [sq_nonneg (A-0.686)]
    linarith only [v₂,w₁,du,mul_le_mul_of_nonneg_right r hk.le]
  obtain ⟨a₁,a₂⟩ := abs_le.mp e₀
  obtain ⟨c₁,c₂⟩ := abs_le.mp e₁
  obtain ⟨v₃,v₄⟩ := abs_le.mp e₂
  obtain ⟨w₃,w₄⟩ := abs_le.mp e₃
  have x : 0.997*A ≤ a+v := by linarith
  have y : 0.997*A ≤ c+w := by linarith
  have z : a+v ≤ 1.005*A := by linarith
  have t : c+w ≤ 1.005*A := by linarith
  have pa : 0 < a+v := by linarith
  have pc : 0 < c+w := by linarith
  have lo : 0.994*A^2 ≤ (c+w)*(a+v) := by
    linarith only [mul_le_mul y x (by positivity) pc.le,sq_nonneg A]
  have hi : (c+w)*(a+v) ≤ 1.02*A^2 := by
    linarith only [mul_le_mul t z pa.le (by positivity),sq_nonneg A]
  have eq : C*c/(c+w) - C*a/(a+v) = C*(c*v-a*w)/((c+w)*(a+v)) := by
    rw [div_sub_div _ _ pc.ne' pa.ne']; ring
  have pos := mul_pos pc pa
  have pk : 0 < A^2*k := by positivity
  have hd : 0 ≤ c*v-a*w := (by positivity : 0 ≤ 0.6*A^2*k).trans low
  rw [eq,lt_div_iff₀ pos,div_lt_iff₀ pos]
  constructor
  · linarith only [pk,low,mul_le_mul_of_nonneg_right hc hd,mul_le_mul_of_nonneg_right hi hk.le]
  · linarith only [pk,high,mul_le_mul_of_nonneg_right hc' hd,mul_le_mul_of_nonneg_right lo hk.le]

private theorem fine_envelope {a b : ℕ → ℝ} {J K : ℝ → ℝ}
    (s : Continuation a J) (t : Continuation b K)
    (bound : ∀ δ ∈ Ioc (0:ℝ) 0.018, FineJump δ (J δ) (K δ)) (n : ℕ) :
    FineEnvelope n (density J n) (density K n) := by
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

private theorem fine_increment {n : ℕ} {C : ℝ} {a b : ℕ → ℝ} {J K : ℝ → ℝ}
    (s : Continuation a J) (t : Continuation b K)
    (bound : ∀ δ ∈ Ioc (0:ℝ) 0.018, FineJump δ (J δ) (K δ))
    (hn : 2200 ≤ n) (hc : 2 ≤ C) (hc' : C ≤ 2.33) :
    let W := area (weight n)
    let q := quotient a b W C
    25/42 < (n:ℝ)^2*(q (n+1)-q n) ∧ (n:ℝ)^2*(q (n+1)-q n) < 480/133 := by
  let W := area (weight n)
  have e := fine_envelope s t bound n
  obtain ⟨al,dl,du⟩ := e.covariance hn
  have s1 := trace_approx s hn (Nat.le_succ n)
  have t1 := trace_approx t hn (Nat.le_succ n)
  rw [next_density s n] at s1
  rw [next_density t n] at t1
  have pn : 2200 ≤ (n:ℝ) := by exact_mod_cast hn
  have p : 0 < (n:ℝ)^2 := by nlinarith
  have ku : 1/(n:ℝ)^2 ≤ 0.000001 := (div_le_iff₀ p).mpr (by nlinarith)
  have H := fine_transfer (e.coarse.moments hn).1 al dl du (one_div_pos.mpr p)
    ku hc hc' (trace_approx s hn le_rfl) s1 (trace_approx t hn le_rfl) t1
  let q := quotient a b W C
  change 25/42*(1/(n:ℝ)^2) < q (n+1)-q n ∧ q (n+1)-q n < 480/133*(1/(n:ℝ)^2) at H
  change 25/42 < (n:ℝ)^2*(q (n+1)-q n) ∧ (n:ℝ)^2*(q (n+1)-q n) < 480/133
  rw [← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one, div_lt_iff₀ p, lt_div_iff₀ p] at H
  rwa [mul_comm]

/-- Every palette, including the entire range m ≥ 11, uses an actual
critical point and the same analytic branch for the two coefficients. -/
theorem analytic_strict (m n : ℕ) (hm : 3 ≤ m) (hn : 2200 ≤ n) :
    25/42 < (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) ∧
      (n:ℝ)^2 * ((ratio m (n+1):ℝ) - (ratio m n:ℝ)) < 480/133 := by
  obtain ⟨r,η,pr⟩ := all_profiles m hm
  have d := pr.data
  let C := 1/(r*exp η)
  have hr := d.series.positive
  have hc : 0 < C := by unfold C; positivity
  have eq : C*r*exp η = 1 := by unfold C; field_simp
  have range := limit_range d hm
  have b := bounds_of_real hr.le d.series.small d.low d.high d.coefficients
  let s := d.series.circle
  let g := s.branch (b.strip s) b.inner
  let t := s.continuation (C := 0) le_rfl (by norm_num) (b.strip s) b.inner g
  let v := s.continuation (C := C) hc.le range.2 (b.strip s) b.inner g
  have h := fine_increment (reflectSign t) v (fun _ hx => pr.jump b g hx eq) hn range.1 range.2
  dsimp only at h
  rw [recover_ratio hm (mass_pos hn) hc hr (n+1) (by omega),
    recover_ratio hm (mass_pos hn) hc hr n (by omega)] at h
  exact h

#print axioms analytic_strict
end KimPark.Increment
