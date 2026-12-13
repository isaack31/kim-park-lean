import Conjectures.KPPhi

/-! Differentiating with respect to the logarithm of the singleton weight
removes one available group. The convention at capacity zero is explicit. -/
noncomputable section
namespace KimPark.Sharp
open Finset
set_option maxHeartbeats 1300000

def factor (m : ℕ) (z y : ℂ) : ℕ → ℂ
  | 0 => Complex.exp y
  | i+1 => smallForest m i z

lemma block_sum (m : ℕ) (z y : ℂ) (n : ℕ) :
    block m z y (n+1) = (∑ i ∈ range (n+1), factor m z y i * block m z y (n-i)) * (n+1:ℂ)⁻¹ := by
  rw [block.eq_2,sum_range_succ']
  simp only [factor,Nat.sub_zero]
  rw [add_comm]
  congr 2
  rw [Fin.sum_univ_eq_sum_range (fun i => smallForest m i z * block m z y (n-1-i))]
  exact sum_congr rfl fun i _ => by rw [show n-1-i = n-(i+1) by omega]

lemma block_mul (m : ℕ) (z y : ℂ) (n : ℕ) :
    (n:ℂ) * block m z y n = ∑ i ∈ range n, factor m z y i * block m z y (n-1-i) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [block_sum,Nat.cast_succ,Nat.add_sub_cancel]
    have h : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
    field_simp

def rate (m : ℕ) (z y : ℂ) (n : ℕ) :=
  if n = 0 then (0:ℂ) else Complex.exp y * block m z y (n-1)

private lemma product_sum (m : ℕ) (z y : ℂ) (n : ℕ) :
    (∑ i ∈ range (n+1),
      ((if i = 0 then Complex.exp y else 0)*block m z y (n-i) +
        factor m z y i * rate m z y (n-i))) =
      ((n:ℂ)+1)*(Complex.exp y * block m z y n) := by
  rw [sum_add_distrib, show (∑ i ∈ range (n+1),
        (if i = 0 then Complex.exp y else 0)*block m z y (n-i)) =
      Complex.exp y * block m z y n by simp [ite_mul], sum_range_succ]
  simp only [Nat.sub_self, rate, if_true,mul_zero,add_zero]
  have h : (∑ i ∈ range n, factor m z y i *
      (if n-i = 0 then 0 else Complex.exp y * block m z y (n-i-1))) =
      Complex.exp y * ((n:ℂ) * block m z y n) := by
    rw [block_mul,mul_sum]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [if_neg (by omega),show n-i-1 = n-1-i by omega]
    ring
  rw [h]
  ring

theorem block_derivative (m : ℕ) (z y : ℂ) (j : ℕ) :
    HasDerivAt (fun v => block m z v j) (rate m z y j) y := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp only [block,rate,if_true]; exact hasDerivAt_const _ _
    | succ n =>
      have df (i : ℕ) : HasDerivAt (fun v => factor m z v i)
          (if i = 0 then Complex.exp y else 0) y := by
        cases i with
        | zero => exact Complex.hasDerivAt_exp _
        | succ k => simp only [factor,Nat.add_one_ne_zero,if_false]; exact hasDerivAt_const _ _
      have h := (HasDerivAt.fun_sum (u := range (n+1))
        (fun i _ => (df i).mul (ih (n-i) (by omega)))).mul_const ((n:ℂ)+1)⁻¹
      rw [product_sum, show ((n:ℂ)+1)*(Complex.exp y*block m z y n)*((n:ℂ)+1)⁻¹ =
          rate m z y (n+1) by
        have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
        simp only [rate,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
        field_simp] at h
      simpa only [block_sum m z _ n] using h

end KimPark.Sharp
