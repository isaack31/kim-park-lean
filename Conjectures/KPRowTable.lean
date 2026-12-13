import Conjectures.KPShortGrid

/-! Integer witnesses sandwich Newton's recurrence. Both the factors
and the coefficients of the recurrence are checked on the same grid. -/
noncomputable section
namespace KimPark.Sharp.Cert
open Real Finset Set
set_option maxHeartbeats 2300000

open KPFinite

structure Range (x : ℝ) (l u : ℕ) : Prop where
  lower : (l:ℝ) ≤ D*x
  upper : (D:ℝ)*x ≤ u

lemma Range.nn {x : ℝ} {l u : ℕ} (e : Range x l u) : 0 ≤ x :=
  nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans e.lower) Dpos

def checkFs (n a f g l u : ℕ) : Bool :=
  checks (fun i =>
    decide (read l i ≤ D + (i+1)*layer a f (i-1)) &&
    decide (D + (i+1)*(layer a g (i-1)+57) ≤ read u i)) (n-1)

lemma fs {m n a f g l u : ℕ} {y : ℝ} (q : (a:ℝ)/D ≤ 0.25)
    (enc : Encloses (fun j => F m (j+1)) f g) (zero : Range (exp y) (read l 0) (read u 0))
    (ok : checkFs n a f g l u = true) (i : ℕ) (hi : i < n) :
    Range (rf m ((a:ℝ)/D) y i) (read l i) (read u i) := by
  cases i with
  | zero => rw [rf_zero]; exact zero
  | succ k =>
    have w := checks_spec (p := fun i =>
      decide (read l i ≤ D + (i+1)*layer a f (i-1)) &&
      decide (D + (i+1)*(layer a g (i-1)+57) ≤ read u i)) ok (k+1) (by omega) (by omega)
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,Nat.add_sub_cancel] at w
    have r := layer_bound enc q k
    have t : rf m ((a:ℝ)/D) y (k+1) = 1 + ((↑(k+1+1):ℝ))*Grid.level
        (fun j => F m (j+1)) ((a:ℝ)/D) k := by
      rw [rf_step,Grid.level]
      push_cast
      congr 1
      rw [show (k:ℝ)+1+1 = k+2 by ring,mul_div_cancel₀ _ (by positivity)]
    rw [t]
    constructor <;> rw [mul_add,mul_one,mul_left_comm (D:ℝ)]
    · have h := (Nat.cast_le (α := ℝ)).mpr w.1
      push_cast at h ⊢
      exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left r.1 (by positivity)))
    · have h := (Nat.cast_le (α := ℝ)).mpr w.2
      push_cast at h ⊢
      exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left r.2 (by positivity))) h

def conv (a b n : ℕ) : ℕ := evalSum (fun j => read a (j-1)*read b (n-j)) n

lemma conv_eq (a b n : ℕ) :
    (conv a b n:ℝ) = ∑ i ∈ range n, (read a i:ℝ)*read b (n-1-i) := by
  simp only [conv,Counts.sum_eval,Nat.cast_sum,Nat.cast_mul,Nat.add_sub_cancel]
  exact sum_congr rfl fun i _ => by rw [show n-(i+1) = n-1-i by omega]

def checkBs (n l u v w : ℕ) : Bool :=
  decide (read v 0 = D) && decide (read w 0 = D) &&
    checks (fun j => decide (j*D*read v j ≤ conv l v j) &&
      decide (conv u w j ≤ j*D*read w j)) n

lemma bs {m n l u v w : ℕ} {s y : ℝ}
    (bounds : ∀ i < n, Range (rf m s y i) (read l i) (read u i))
    (ok : checkBs n l u v w = true) (j : ℕ) (hj : j ≤ n) :
    Range (rb m s y j) (read v j) (read w j) := by
  simp only [checkBs,Bool.and_eq_true,decide_eq_true_eq] at ok
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases z : j = 0
    · rw [z,ok.1.1,ok.1.2]
      constructor <;> simp [rb,block]
    have a := checks_spec ok.2 j (by omega) hj
    simp only [Bool.and_eq_true,decide_eq_true_eq] at a
    have dp := Dpos
    have jp : 0 < (j:ℝ) := by positivity
    have eq : (j:ℝ)*D*(D*rb m s y j) =
        ∑ i ∈ range j, ((D:ℝ)*rf m s y i)*(D*rb m s y (j-1-i)) := by
      rw [show (j:ℝ)*D*(D*rb m s y j) = D*D*((j:ℝ)*rb m s y j) by ring,
        rb,real_block_rec,mul_sum]
      apply sum_congr rfl
      intro i _
      unfold rf rb
      ring
    constructor
    · apply le_of_mul_le_mul_left _ (mul_pos jp dp)
      rw [eq]
      have r : (j:ℝ)*D*read v j ≤ conv l v j := by exact_mod_cast a.1
      rw [conv_eq] at r
      refine r.trans (sum_le_sum fun i hi => ?_)
      have f := bounds i ((mem_range.mp hi).trans_le hj)
      have b := ih (j-1-i) (by omega) (by omega)
      exact mul_le_mul f.lower b.lower (by positivity) (mul_nonneg dp.le f.nn)
    · apply le_of_mul_le_mul_left _ (mul_pos jp dp)
      rw [eq]
      have r : (conv u w j:ℝ) ≤ (j:ℝ)*D*read w j := by exact_mod_cast a.2
      rw [conv_eq] at r
      refine le_trans (sum_le_sum fun i hi => ?_) r
      have f := bounds i ((mem_range.mp hi).trans_le hj)
      have b := ih (j-1-i) (by omega) (by omega)
      exact mul_le_mul f.upper b.upper (mul_nonneg dp.le b.nn) (by positivity)

end KimPark.Sharp.Cert
