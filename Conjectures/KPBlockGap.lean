import Conjectures.KPBlockDerivative

/-! Lower bound for the contribution of exactly n+1 nonempty groups.
It is enough to keep the singleton term of each positive cycle. -/
noncomputable section
namespace KimPark.Sharp
open Finset Real
open scoped ComplexConjugate
set_option maxHeartbeats 1300000

theorem singleton_gap {X A : ℕ → ℝ} {r : ℝ} (p : 0 ≤ r) (z : A 0 = 1)
    (hx : ∀ i, 1+r^(i+1) ≤ X i)
    (recA : ∀ n : ℕ, (n:ℝ)*A n = ∑ i ∈ range n, X i * A (n-1-i))
    (n : ℕ) : r^(n+1) ≤ A (n+1)-A n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let g (i : ℕ) := A (n-i)-A (n-1-i)
    have tel : ∑ i ∈ range n, g i = A n-1 := by
      rw [← sum_range_reflect g]
      have h : (∑ i ∈ range n, g (n-1-i)) = ∑ i ∈ range n, (A (i+1)-A i) := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        simp only [g,show n-(n-1-i) = i+1 by omega,show n-1-(n-1-i) = i by omega]
      rw [h,sum_range_sub,z]
    have row : ∀ i ∈ range n, g i + r^(n+1) ≤ X i * g i := by
      intro i hi
      have := mem_range.mp hi
      have u : r^(n-i) ≤ g i := by
        have e := ih (n-1-i) (by omega)
        rwa [show n-1-i+1 = n-i by omega] at e
      have k := mul_le_mul (show r^(i+1) ≤ X i-1 by linarith [hx i]) u
        (pow_nonneg p _) (by linarith [hx i,pow_nonneg p (i+1)])
      rw [← pow_add,show i+1+(n-i)=n+1 by omega] at k
      linarith
    have e := sum_le_sum row
    rw [sum_add_distrib,tel,sum_const,card_range,nsmul_eq_mul] at e
    simp only [g,mul_sub,sum_sub_distrib] at e
    have t := recA (n+1)
    rw [Nat.add_sub_cancel,sum_range_succ,Nat.sub_self,z,Nat.cast_succ,mul_one] at t
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+1 by positivity)
    linarith [recA n,hx n]

lemma real_block_rec (m : ℕ) (r η : ℝ) (n : ℕ) :
    (n:ℝ)*(block m r η n).re =
      ∑ i ∈ range n, (factor m r η i).re * (block m r η (n-1-i)).re := by
  have h := congrArg Complex.re (block_mul m r η n)
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
    Complex.re_sum] at h
  rw [h]
  apply sum_congr rfl
  intro i _
  have s := block_conj m r η (n-1-i)
  rw [Complex.conj_ofReal,Complex.conj_ofReal] at s
  have k := congrArg Complex.im s
  rw [Complex.conj_im] at k
  rw [show (block m r η (n-1-i)).im = 0 by linarith,mul_zero,sub_zero]

lemma factor_lower (m : ℕ) {r η : ℝ} (p : 0 ≤ r) (q : r ≤ 0.25) (l : 0.59 ≤ η)
    (hsm : Summable (fun j : ℕ => (F m j:ℝ)*r^j)) (i : ℕ) : 1 + r^(i+1) ≤ (factor m r η i).re := by
  cases i with
  | zero =>
    simp [factor,← Complex.ofReal_exp]
    linarith [add_one_le_exp η]
  | succ k =>
    have sm : Summable (fun j : ℕ => (F m (j+1):ℝ)*(r^(j+1))^(k+2)) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ ((summable_nat_add_iff 1).mpr hsm)
      intro j
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact pow_le_of_le_one (pow_nonneg p _) (pow_le_one₀ p (by linarith)) (by omega)
    have cap : 1 ≤ F m 1 := by
      have g : B m m 0 ≤ F m 1 := (canonical m).T_le_F 1
      exact (show 1 = B m m 0 from ((canonical m).b0 m).symm).trans_le g
    simp only [factor,smallForest,repeatAt,sectorTerm]
    have b := sm.le_tsum 0 (fun j _ => by positivity)
    simp only [Nat.zero_add,pow_one] at b
    have h := (mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ F m 1 by exact_mod_cast cap)
      (pow_nonneg p (k+2))).trans b
    rw [one_mul] at h
    have eq := (Complex.hasSum_ofReal.mpr sm.hasSum).tsum_eq
    simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow] at eq
    rw [eq,Complex.add_re,Complex.one_re,Complex.ofReal_re]
    exact add_le_add le_rfl h

end KimPark.Sharp
