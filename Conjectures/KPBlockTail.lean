import Conjectures.KPFiniteTests

/-! A geometric tail in the palette index. Subtracting consecutive
Newton identities cancels all contributions of empty forests.
This works even when the singleton weight is less than one. -/
noncomputable section
namespace KimPark.Sharp.Cert
open Real Finset Set
set_option maxHeartbeats 2300000

def delta (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => b (j+1) - b j

lemma delta_rec (b a : ℕ → ℝ) (start : b 0 = 1)
    (recb : ∀ n : ℕ, (n:ℝ)*b n = ∑ i ∈ range n, a i*b (n-1-i)) (n : ℕ) :
    ((n:ℝ)+1)*delta b (n+1) = ∑ i ∈ range (n+1), (a i-1)*delta b (n-i) := by
  have t : ∑ i ∈ range (n+1), delta b (n-i) = b n := by
    have e := sum_range_reflect (delta b) (n+1)
    rw [Nat.add_sub_cancel] at e
    rw [e,sum_range_succ']
    simp only [delta,sum_range_sub,start]
    ring
  simp only [sub_mul,one_mul,sum_sub_distrib,t]
  have u := recb (n+1)
  rw [Nat.cast_succ,Nat.add_sub_cancel,sum_range_succ,Nat.sub_self,start,mul_one] at u
  rw [sum_range_succ,Nat.sub_self,delta,delta,mul_one]
  have h : (∑ i ∈ range n, a i * delta b (n-i)) =
      (∑ i ∈ range n, a i*b (n-i)) - ∑ i ∈ range n, a i*b (n-1-i) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show n-i = n-1-i+1 by omega,delta,mul_sub]
  rw [h]
  linarith [recb n]

lemma delta_cap (b a : ℕ → ℝ) (start : b 0 = 1)
    (recb : ∀ n : ℕ, (n:ℝ)*b n = ∑ i ∈ range n, a i*b (n-1-i))
    (cap : ∀ i, |a i-1| ≤ (1/4:ℝ)^i) (n : ℕ) :
    |delta b n| ≤ 8*(1/2:ℝ)^n := by
  have weak (j : ℕ) : |delta b j| ≤ 1 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => simp [delta]
      | succ k =>
        apply le_of_mul_le_mul_left _ (show (0:ℝ) < k+1 by positivity)
        rw [← abs_of_nonneg (show (0:ℝ) ≤ k+1 by positivity),← abs_mul,
          delta_rec b a start recb,abs_of_nonneg (show (0:ℝ) ≤ k+1 by positivity)]
        refine (abs_sum_le_sum_abs ..).trans ?_
        have h := sum_le_sum (s := range (k+1)) (fun i (_ : i ∈ range (k+1)) =>
          show |(a i-1)*delta b (k-i)| ≤ 1 from by
            rw [abs_mul]
            exact mul_le_one₀ ((cap i).trans (pow_le_one₀ (by norm_num) (by norm_num)))
              (abs_nonneg _) (ih _ (by omega)))
        simpa using h
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 3
    · exact (weak n).trans (by interval_cases n <;> norm_num)
    obtain _|k := n
    · omega
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k+1 by positivity)
    rw [← abs_of_nonneg (show (0:ℝ) ≤ k+1 by positivity),← abs_mul,
      delta_rec b a start recb,abs_of_nonneg (show (0:ℝ) ≤ k+1 by positivity)]
    refine (abs_sum_le_sum_abs ..).trans ?_
    have h := sum_le_sum (s := range (k+1)) (fun i (hi : i ∈ range (k+1)) =>
      show |(a i-1)*delta b (k-i)| ≤ 8*(1/2:ℝ)^k * (1/2:ℝ)^i from by
        rw [abs_mul]
        have e := mul_le_mul (cap i) (ih (k-i) (by omega)) (abs_nonneg _) (by positivity)
        apply e.trans_eq
        have l : i ≤ k := by have := mem_range.mp hi; omega
        rw [show (1/4:ℝ) = 1/2*(1/2) by norm_num,mul_pow]
        have h' : (1/2:ℝ)^i * (1/2:ℝ)^(k-i) = (1/2:ℝ)^k := by rw [← pow_add,Nat.add_sub_of_le l]
        rw [← h']
        ring)
    rw [← mul_sum] at h
    have t := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have z : (∑ i ∈ range (k+1), (1/2:ℝ)^i) ≤ 2 :=
      (t.summable.sum_le_tsum _ (by intros; positivity)).trans_eq (t.tsum_eq.trans (by norm_num))
    refine h.trans ((mul_le_mul_of_nonneg_left z (by positivity)).trans ?_)
    rw [pow_succ]
    have l : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr l) (show (0:ℝ) ≤ (1/2:ℝ)^k by positivity)]

end KimPark.Sharp.Cert
