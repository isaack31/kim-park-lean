import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The determinant estimate for the Kim–Park ratios.
The inputs are a probability law, two moment bounds and the bounds on the
two jump functions. The passage from tree counts to these inputs and the
finite computation are separate parts of the manuscript.
-/
noncomputable section
namespace KimPark.Increment
open MeasureTheory
set_option maxHeartbeats 800000

/-- A quadratic minorant valid whichever side of the weighted mean h we are on. -/
theorem minorant {x p d : ℝ} (h : ℝ)
    (hp : 0.59 ≤ p) (hp' : p ≤ 0.86) (hd : 0.34*x ≤ d) (hd' : d ≤ 1.02*x) :
    0.2006*(x-h)^2 - 0.0731*x^2 ≤
      p*x*d - h*(p*d) - (0.68*h)*(p*x - h*p) := by
  -- Completing the square leaves the product of the two margins for d.
  have hc : 0.34*(x-h)^2 - 0.085*x^2 ≤ (x-h)*(d - 0.68*h) := by
    linarith only [sq_nonneg (d - 0.68*h), mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hd')]
  have hpos : 0 ≤ p := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hc hpos,
    mul_le_mul_of_nonneg_right hp (sq_nonneg (x-h)),
    mul_le_mul_of_nonneg_right hp' (sq_nonneg x)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- k is 1/n^2. The beta law enters only via its variance and second moment. -/
theorem moment_determinant (x p d : Ω → ℝ) {k : ℝ} (hk : 0 < k)
    (hx : ∀ i, 0 ≤ x i) (hp : ∀ i, 0.59 ≤ p i ∧ p i ≤ 0.86)
    (hd : ∀ i, 0.34*x i ≤ d i ∧ d i ≤ 1.02*x i)
    (ip : Integrable p μ) (ix : Integrable (fun i => p i*x i) μ)
    (id' : Integrable (fun i => p i*d i) μ) (iz : Integrable (fun i => p i*x i*d i) μ)
    (iq : ∀ h : ℝ, Integrable (fun i => (x i-h)^2) μ)
    (lo : ∀ h : ℝ, 1.49*k ≤ ∫ i, (x i-h)^2 ∂μ)
    (hi : (∫ i, (x i)^2 ∂μ) ≤ 3.75*k) :
    let a := ∫ i, p i ∂μ
    let q := ∫ i, p i*x i ∂μ
    let b := ∫ i, p i*d i ∂μ
    let z := ∫ i, p i*x i*d i ∂μ
    0.014*k < a*z - q*b ∧ a*z - q*b < 2.83*k := by
  let a := ∫ i, p i ∂μ
  let q := ∫ i, p i*x i ∂μ
  let b := ∫ i, p i*d i ∂μ
  let z := ∫ i, p i*x i*d i ∂μ
  change 0.014*k < a*z - q*b ∧ a*z - q*b < 2.83*k
  have ha : 0.59 ≤ a := by
    have t := integral_mono (integrable_const (μ := μ) (0.59 : ℝ)) ip (fun i => (hp i).1)
    simpa [a] using t
  have ha' : a ≤ 0.86 := by
    have t := integral_mono ip (integrable_const (μ := μ) (0.86 : ℝ)) (fun i => (hp i).2)
    simpa [a] using t
  have apos : 0 < a := by linarith
  have isq : Integrable (fun i => (x i)^2) μ := by simpa using iq 0
  constructor
  · let h := q/a
    have hm : h*a = q := div_mul_cancel₀ _ (ne_of_gt apos)
    have left : Integrable (fun i => p i*x i*d i - h*(p i*d i)) μ := iz.sub (id'.const_mul h)
    have right : Integrable (fun i => p i*x i - h*p i) μ := ix.sub (ip.const_mul h)
    have t := integral_mono (((iq h).const_mul 0.2006).sub (isq.const_mul 0.0731))
      (left.sub (right.const_mul (0.68*h)))
      (fun i => minorant h (hp i).1 (hp i).2 (hd i).1 (hd i).2)
    simp only [Pi.sub_apply, integral_sub ((iq h).const_mul 0.2006) (isq.const_mul 0.0731),
      integral_sub left (right.const_mul (0.68*h)),
      integral_sub iz (id'.const_mul h), integral_const_mul, integral_sub ix (ip.const_mul h)] at t
    change 0.2006*(∫ i, (x i-h)^2 ∂μ) - 0.0731*(∫ i, (x i)^2 ∂μ) ≤
      z - h*b - 0.68*h*(q-h*a) at t
    rw [hm, sub_self, mul_zero, sub_zero] at t
    have main : 0.024*k ≤ z-h*b := by linarith [lo h]
    have scale := congrArg (fun c : ℝ => c*b) hm
    change h*a*b=q*b at scale
    nlinarith only [mul_le_mul_of_nonneg_left main apos.le,
      mul_le_mul_of_nonneg_right ha hk.le, scale, hk]
  · have pn (i) : 0 ≤ p i := by linarith [(hp i).1]
    have dn (i) : 0 ≤ d i := le_trans (by have := hx i; positivity) (hd i).1
    have qn : 0 ≤ q := integral_nonneg (fun i => mul_nonneg (pn i) (hx i))
    have bn : 0 ≤ b := integral_nonneg (fun i => mul_nonneg (pn i) (dn i))
    have t := integral_mono iz (isq.const_mul (0.86*1.02)) (fun i => by
      change p i * x i * d i ≤ 0.86*1.02*(x i)^2
      have l := mul_le_mul (mul_le_mul_of_nonneg_right (hp i).2 (hx i)) (hd i).2
        (dn i) (mul_nonneg (by norm_num) (hx i))
      linarith only [l])
    rw [integral_const_mul] at t
    have main : z ≤ 0.86*1.02*3.75*k := by unfold z; linarith
    nlinarith only [mul_nonneg qn bn, mul_le_mul_of_nonneg_left main apos.le,
      mul_le_mul_of_nonneg_right ha' hk.le, hk]

/-- Each perturbed product contributes at most half the determinant error. -/
theorem product_error {k x y a b : ℝ} (hk : k ≤ 1) (hx : |x| ≤ 1)
    (hy : |y| ≤ 1) (ha : |a-x| ≤ k/1000) (hb : |b-y| ≤ k/1000) :
    |a*b-x*y| ≤ 0.0025*k := by
  have ha' : |a| ≤ 1.5 := by linarith [abs_sub_abs_le_abs_sub a x]
  have e : a*b-x*y = (a-x)*y+a*(b-y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₀ : 0 ≤ k := by linarith [abs_nonneg (a-x)]
  linarith only [mul_le_mul ha hy (abs_nonneg _) (by positivity),
    mul_le_mul ha' hb (abs_nonneg _) (by norm_num)]

/-- The same determinant perturbation applies to both sets of increment bounds. -/
theorem determinant_error {A Q B Z a c v w k : ℝ} (hk : k ≤ 1)
    (m₀ : |A| ≤ 1) (m₁ : |A-Q| ≤ 1) (m₂ : |B| ≤ 1) (m₃ : |B-Z| ≤ 1)
    (e₀ : |a-A| ≤ k/1000) (e₁ : |c-(A-Q)| ≤ k/1000)
    (e₂ : |v-B| ≤ k/1000) (e₃ : |w-(B-Z)| ≤ k/1000) :
    |c*v-a*w-(A*Z-Q*B)| ≤ 0.005*k := by
  obtain ⟨l₁,u₁⟩ := abs_le.mp (product_error hk m₁ m₂ e₁ e₂)
  obtain ⟨l₀,u₀⟩ := abs_le.mp (product_error hk m₀ m₃ e₀ e₃)
  rw [abs_le]
  constructor <;> linarith

lemma quotient_difference {a c v w : ℝ} (C : ℝ) (pa : 0 < a+v) (pc : 0 < c+w) :
    C*c/(c+w) - C*a/(a+v) = C*(c*v-a*w)/((c+w)*(a+v)) := by
  rw [div_sub_div _ _ pc.ne' pa.ne']
  ring

/-- A, Q, B, Z are the four moments Ep, E(px), E(pd), E(pxd).
The four lower-case inputs are the normalized coefficients for two
successive orders, with their individual approximation bounds. -/
theorem increment_of_moments {A Q B Z a c v w C k : ℝ}
    (hk : 0 < k) (hk' : k ≤ 1) (hc : 2 ≤ C) (hc' : C ≤ 2.33)
    (hdet : 0.014*k < A*Z-Q*B ∧ A*Z-Q*B < 2.83*k)
    (m₀ : |A| ≤ 1) (m₁ : |A-Q| ≤ 1) (m₂ : |B| ≤ 1) (m₃ : |B-Z| ≤ 1)
    (e₀ : |a-A| ≤ k/1000) (e₁ : |c-(A-Q)| ≤ k/1000)
    (e₂ : |v-B| ≤ k/1000) (e₃ : |w-(B-Z)| ≤ k/1000)
    (s₀ : 0.58 ≤ a+v ∧ a+v ≤ 1) (s₁ : 0.58 ≤ c+w ∧ c+w ≤ 1) :
    k/100 < C*c/(c+w) - C*a/(a+v) ∧ C*c/(c+w) - C*a/(a+v) < 20*k := by
  obtain ⟨hl,hu⟩ := hdet
  obtain ⟨loErr,hiErr⟩ := abs_le.mp (determinant_error hk' m₀ m₁ m₂ m₃ e₀ e₁ e₂ e₃)
  have low : 0.009*k < c*v-a*w := by linarith
  have up : c*v-a*w < 2.835*k := by linarith
  have pa : 0 < a+v := by linarith [s₀.1]
  have pc : 0 < c+w := by linarith [s₁.1]
  have pos := mul_pos pc pa
  have lo := mul_le_mul s₁.1 s₀.1 (by norm_num) pc.le
  have hi := mul_le_mul s₁.2 s₀.2 pa.le (by norm_num)
  rw [quotient_difference C pa pc, lt_div_iff₀ pos, div_lt_iff₀ pos]
  have hd : 0 < c*v-a*w := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hc hd.le,
      mul_le_mul_of_nonneg_left hi hk.le, low, hk]
  · linarith only [mul_le_mul_of_nonneg_right hc' hd.le,
      mul_le_mul_of_nonneg_left lo hk.le, up, hk]

end KimPark.Increment
