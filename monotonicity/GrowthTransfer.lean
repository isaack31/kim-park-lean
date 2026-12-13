import GrowthCovariance
import GrowthTrace
import Increment

/-! Scale by the same mass at both orders. A single factor A in the
denominator bound cancels the scale in the covariance estimate. -/
noncomputable section
namespace KimPark.Increment
open Real Set KimPark.Sharp
set_option maxHeartbeats 1800000

private theorem MomentBounds.transfer {n : ℕ} {A Q B Z k a c v w C : ℝ}
    (h : MomentBounds n A Q B Z) (hn : 2200 ≤ n)
    (dl : 0.64*A*k ≤ A*Z-Q*B) (du : A*Z-Q*B ≤ 1.043*A*k)
    (hk : 0 < k) (hk' : k ≤ 1) (hc : 2 ≤ C) (hc' : C ≤ 2.33)
    (e₀ : |a-A| ≤ k/1000) (e₁ : |c-(A-Q)| ≤ k/1000)
    (e₂ : |v-B| ≤ k/1000) (e₃ : |w-(B-Z)| ≤ k/1000) :
    25/42*k < C*c/(c+w) - C*a/(a+v) ∧ C*c/(c+w) - C*a/(a+v) < 480/133*k := by
  obtain ⟨al,au,zl,zb,bq,qu⟩ := h
  have pn : (2200:ℝ) ≤ n := by exact_mod_cast hn
  have q : Q ≤ 0.001 := qu.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have err : |c*v-a*w-(A*Z-Q*B)| ≤ 0.005*k := by
    refine determinant_error hk' ?_ ?_ ?_ ?_ e₀ e₁ e₂ e₃ <;> rw [abs_le] <;> constructor <;> linarith
  rw [abs_le] at err
  have ak := mul_le_mul_of_nonneg_right al hk.le
  have low : 0.4*k ≤ c*v-a*w := by linarith only [dl,err.1,ak,hk]
  have high : c*v-a*w ≤ 1.051*A*k := by linarith only [du,err.2,ak,hk]
  obtain ⟨a₁,a₂⟩ := abs_le.mp e₀
  obtain ⟨c₁,c₂⟩ := abs_le.mp e₁
  obtain ⟨v₁,v₂⟩ := abs_le.mp e₂
  obtain ⟨w₁,w₂⟩ := abs_le.mp e₃
  have pa : 0 < a+v := by linarith
  have pc : 0.683 ≤ c+w := by linarith
  have pos : 0 < c+w := by linarith
  have lo : 0.68*A ≤ (c+w)*(a+v) := by
    linarith only [mul_le_mul_of_nonneg_right pc pa.le,al,zl,zb,a₁,v₁,hk']
  have hi : (c+w)*(a+v) ≤ 1 :=
    mul_le_one₀ (by linarith) pa.le (by linarith)
  have hd : 0 ≤ c*v-a*w := (by positivity : 0 ≤ 0.4*k).trans low
  rw [quotient_difference C pa pos,lt_div_iff₀ (mul_pos pos pa),div_lt_iff₀ (mul_pos pos pa)]
  constructor
  · linarith only [hk,low,mul_le_mul_of_nonneg_right hc hd,mul_le_mul_of_nonneg_left hi hk.le]
  · linarith only [hk,ak,high,mul_le_mul_of_nonneg_right hc' hd,mul_le_mul_of_nonneg_left lo hk.le]

/-- The two pairs of contour approximations yield the sharp increment,
the lower coefficient estimate and the convergence rate together. -/
theorem trace_increment {n : ℕ} {C : ℝ} {a b : ℕ → ℝ} {J K : ℝ → ℝ}
    (s : Continuation a J) (t : Continuation b K)
    (bound : ∀ δ ∈ Ioc (0:ℝ) 0.018, FineJump δ (J δ) (K δ))
    (hn : 2200 ≤ n) (hc : 2 ≤ C) (hc' : C ≤ 2.33) :
    let W := area (weight n)
    let q := quotient a b W C
    (25/42 < (n:ℝ)^2*(q (n+1)-q n) ∧ (n:ℝ)^2*(q (n+1)-q n) < 480/133) ∧
    0.58 ≤ normalized W (a n) ∧ |q n-C| ≤ 10/(n:ℝ) := by
  let W := area (weight n)
  obtain ⟨moments,dl,du⟩ := (jump_envelope s t bound n).covariance hn
  have s0 := trace_approx s hn le_rfl
  have t0 := trace_approx t hn le_rfl
  refine ⟨?_,moments.approx hn hc hc' s0 t0⟩
  have s1 := trace_approx s hn (Nat.le_succ n)
  have t1 := trace_approx t hn (Nat.le_succ n)
  rw [next_density s n] at s1
  rw [next_density t n] at t1
  have pn : 1 ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
  have p := zero_lt_one.trans_le pn
  have H := moments.transfer hn dl du (one_div_pos.mpr p)
    ((div_le_iff₀ p).mpr (by simpa using pn)) hc hc' s0 s1 t0 t1
  let q := quotient a b W C
  change 25/42*(1/(n:ℝ)^2) < q (n+1)-q n ∧ q (n+1)-q n < 480/133*(1/(n:ℝ)^2) at H
  change 25/42 < (n:ℝ)^2*(q (n+1)-q n) ∧ (n:ℝ)^2*(q (n+1)-q n) < 480/133
  rw [← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one, div_lt_iff₀ p, lt_div_iff₀ p] at H
  rwa [mul_comm]

end KimPark.Increment
