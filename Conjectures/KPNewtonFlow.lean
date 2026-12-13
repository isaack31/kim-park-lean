import Conjectures.KPLeast
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A summable Newton recurrence. An inequality suffices for truncations.
The marking variable u is independent of the vertex weight. -/
noncomputable section
namespace KimPark.Sharp
open Real Set Finset Filter Topology
set_option maxHeartbeats 1100000

def series (a : ℕ → ℝ) (u : ℝ) := ∑' i : ℕ, a i * u^i
def primitive (a : ℕ → ℝ) (u : ℝ) :=
  ∑' i : ℕ, a i / (i+1:ℝ) * u^(i+1)
def conv (a b : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), a i * b (n-i)
def mark (b : ℕ → ℝ) (n : ℕ) := (n+1:ℝ)*b (n+1)

lemma damped {a : ℕ → ℝ} (s : Summable a) {u : ℝ} (p : |u| ≤ 1) :
    Summable (fun i => a i * u^i) := by
  apply Summable.of_norm_bounded s.abs
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) p)

lemma conv_sum {a b : ℕ → ℝ} (sa : Summable a) (sb : Summable b)
    {u : ℝ} (p : |u| ≤ 1) :
    HasSum (fun n => conv a b n * u^n) (series a u * series b u) := by
  have t := hasSum_sum_range_mul_of_summable_norm
    (f := fun i => a i * u^i) (g := fun i => b i * u^i)
    (by simpa only [Real.norm_eq_abs] using (damped sa p).abs)
    (by simpa only [Real.norm_eq_abs] using (damped sb p).abs)
  apply t.congr_fun
  intro n
  rw [conv,sum_mul]
  apply sum_congr rfl
  intro i hi
  have l := Nat.le_of_lt_succ (mem_range.mp hi)
  calc
    _ = a i * b (n-i) * (u^i*u^(n-i)) := by rw [← pow_add,Nat.add_sub_of_le l]
    _ = _ := by ring

lemma series_cont {a : ℕ → ℝ} (s : Summable a) : ContinuousOn (series a) (Icc 0 1) := by
  refine continuousOn_tsum (f := fun i u => a i * u^i) (by intro i; fun_prop) s.abs ?_
  intro i x hx
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)

lemma primitive_cont {a : ℕ → ℝ} (s : Summable a) :
    ContinuousOn (primitive a) (Icc 0 1) := by
  refine continuousOn_tsum (f := fun i u => a i / (i+1:ℝ) * u^(i+1))
    (by intro i; fun_prop) s.abs ?_
  intro i x hx
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hx.1,abs_div,abs_of_pos (by positivity : 0 < (i+1:ℝ))]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx.1 hx.2)).trans
    (div_le_self (abs_nonneg _) (by simp))

lemma primitive_deriv {a : ℕ → ℝ} (s : Summable a) {u : ℝ} (h : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (primitive a) (series a u) u := by
  let f (i : ℕ) (x : ℝ) := a i / (i+1:ℝ) * x^(i+1)
  have der (i : ℕ) (x : ℝ) (_ : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (f i) (a i * x^i) x := by
    have d := (((hasDerivAt_id' x).pow (i+1)).const_mul (a i / (i+1:ℝ)))
    rw [Nat.add_sub_cancel,Nat.cast_succ,mul_one,← mul_assoc,div_mul_cancel₀ _ (by positivity)] at d
    exact d
  have le (i : ℕ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ‖a i * x^i‖ ≤ |a i| := by
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos hx.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)
  have ss : Summable (fun i => f i u) := by
    refine Summable.of_norm_bounded s.abs ?_
    intro i
    unfold f
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos h.1,abs_div,abs_of_pos (by positivity : 0 < (i+1:ℝ))]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h.1.le h.2.le)).trans
      (div_le_self (abs_nonneg _) (by simp))
  exact hasDerivAt_tsum_of_isPreconnected s.abs isOpen_Ioo isPreconnected_Ioo der le h
    ss h

lemma series_deriv {b : ℕ → ℝ} (sb : Summable b) (s : Summable (mark b)) {u : ℝ} (h : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (series b) (series (mark b) u) u := by
  have e : ∀ᶠ x in 𝓝 u, series b x = primitive (mark b) x + b 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds h] with x hx
    have j : primitive (mark b) x = ∑' i : ℕ, b (i+1)*x^(i+1) := by
      unfold primitive mark
      apply tsum_congr
      intro i
      rw [mul_div_cancel_left₀ _ (by positivity)]
    rw [j,add_comm]
    have sm : Summable (fun i => b i*x^i) := by
      exact damped sb (by rw [abs_of_pos hx.1]; exact hx.2.le)
    simpa [series] using sm.tsum_eq_zero_add
  exact ((primitive_deriv s h).add_const (b 0)).congr_of_eventuallyEq e
end KimPark.Sharp
