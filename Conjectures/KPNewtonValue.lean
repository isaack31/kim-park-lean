import Conjectures.KPNewtonFlow

/-! The weighted recurrence compares the total mass with the exponential
of the cycle sum. Equality follows when every recurrence is exact. -/
noncomputable section
namespace KimPark.Sharp
open Real Set Finset
set_option maxHeartbeats 1300000

lemma series_one (a : ℕ → ℝ) : series a 1 = ∑' i, a i := by simp [series]

lemma series_zero (a : ℕ → ℝ) : series a 0 = a 0 := by
  rw [series,tsum_eq_single 0]
  · simp
  · intro j h
    simp [zero_pow h]

lemma series_conv {a b : ℕ → ℝ} (sa : Summable a) (sb : Summable b)
    {u : ℝ} (hu : |u| ≤ 1) : series (conv a b) u = series a u * series b u :=
  (conv_sum sa sb hu).tsum_eq

lemma newton_mean {a b : ℕ → ℝ} (sa : Summable a) (sb : Summable b)
    (sm : Summable (mark b)) (b0 : b 0 = 1) :
    ∃ u ∈ Ioo (0:ℝ) 1, (∑' j, b j)*exp (-(primitive a 1)) - 1 =
      (series (mark b) u - series (conv a b) u) * exp (-(primitive a u)) := by
  let f (u : ℝ) := series b u * exp (-primitive a u)
  have hc : ContinuousOn f (Icc 0 1) :=
    (series_cont sb).mul (continuous_exp.comp_continuousOn (primitive_cont sa).neg)
  let d (u : ℝ) := (series (mark b) u - series (conv a b) u) * exp (-(primitive a u))
  have hd (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : HasDerivAt f (d u) u := by
    have e := (series_deriv sb sm hu).mul (primitive_deriv sa hu).neg.exp
    unfold d
    rw [series_conv sa sb (by rw [abs_of_pos hu.1]; exact hu.2.le)]
    convert e using 1
    simp only [Pi.neg_apply]
    ring
  obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one hc hd
  refine ⟨u,hu,?_⟩
  have v0 : primitive a 0 = 0 := by simp [primitive]
  simpa only [f,d,series_one,series_zero,v0,b0,neg_zero,exp_zero,mul_one,sub_zero,div_one]
    using eq.symm

theorem newton_upper {a b : ℕ → ℝ} (sa : Summable a) (sb : Summable b)
    (nn : ∀ i, 0 ≤ b i) (b0 : b 0 = 1) (le : ∀ n, mark b n ≤ conv a b n) :
    (∑' j, b j) ≤ exp (primitive a 1) := by
  have sc : Summable (conv a b) := by
    simpa using (conv_sum sa sb (u := 1) (by norm_num)).summable
  have sm := Summable.of_nonneg_of_le (fun n => show 0 ≤ mark b n from
    mul_nonneg (by positivity) (nn _)) le sc
  obtain ⟨u,h,e⟩ := newton_mean sa sb sm b0
  have p := h.1
  have v : |u| ≤ 1 := by rw [abs_of_pos p]; exact h.2.le
  have h1 : series (mark b) u ≤ series (conv a b) u :=
    (damped sm v).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_right (le i)
      (by positivity)) (damped sc v)
  have h2 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (exp_pos (-primitive a u)).le
  rw [← e,exp_neg,← div_eq_mul_inv,sub_nonpos,div_le_iff₀ (exp_pos _),one_mul] at h2
  exact h2

theorem newton_exact {a b : ℕ → ℝ} (sa : Summable a) (sb : Summable b)
    (b0 : b 0 = 1) (eq : ∀ n, mark b n = conv a b n) :
    (∑' j, b j) = exp (primitive a 1) := by
  have sm : Summable (mark b) := by
    rw [funext eq]
    simpa using (conv_sum sa sb (u := 1) (by norm_num)).summable
  obtain ⟨u,_,e⟩ := newton_mean sa sb sm b0
  rw [funext eq,sub_self,zero_mul,sub_eq_zero,exp_neg,← div_eq_mul_inv,div_eq_iff (exp_pos _).ne',
    one_mul] at e
  exact e

end KimPark.Sharp
