import Conjectures.KPRowTable

/-! A single table covers every capacity m ≥ 11. For the last five
blocks we check every permitted index up to 34 and use the geometric
tail above it. For smaller palettes each index is exact. -/
noncomputable section
namespace KimPark.Sharp.Cert
open Real Finset Set
set_option maxHeartbeats 2300000

open KPFinite

def stop (c : ℕ) := if c = 11 then 34 else c
def pad (c : ℕ) := if c = 11 then 500000 else 0
def last (c k : ℕ) := if c = 11 then 34 else c-k

def slotTest (c v w l u k : ℕ) : Bool :=
  checks (fun t =>
    let j := c-k+(t-1)
    decide (read l k + pad c ≤ read v j) &&
    decide (read w j + pad c ≤ read u k)) (last c k - (c-k) + 1)

lemma slots {m c v w l u : ℕ} {s y : ℝ} (p : 0 ≤ s) (q : s ≤ 0.25)
    (e : exp y ≤ 2) (hm : min m 11 = c)
    (rows : ∀ j ≤ stop c, Range (rb m s y j) (read v j) (read w j))
    {k : ℕ} (ok : slotTest c v w l u k = true) :
    Range (rb m s y (m-k)) (read l k) (read u k) := by
  let j := min (m-k) (stop c)
  have lo : c-k ≤ j := by unfold j stop; split <;> omega
  have hi : j ≤ last c k := by unfold j stop last; split_ifs <;> omega
  have a := rows j (min_le_right ..)
  unfold slotTest at ok
  have b := checks_spec ok (j-(c-k)+1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel,Nat.add_sub_of_le lo,Bool.and_eq_true,decide_eq_true_eq] at b
  have l' : (read l k:ℝ) + pad c ≤ read v j := by exact_mod_cast b.1
  have u' : (read w j:ℝ) + pad c ≤ read u k := by exact_mod_cast b.2
  have er : (D:ℝ)*|rb m s y (m-k) - rb m s y j| ≤ pad c := by
    by_cases h : m-k ≤ stop c
    · simp [j,min_eq_left h]
    have hc : c = 11 := by unfold stop at h; split at h <;> omega
    have eq : j = 34 := by rw [show j = stop c from min_eq_right (le_of_not_ge h),stop,if_pos hc]
    refine (mul_le_mul_of_nonneg_left (block_tail m p q e j (m-k) (min_le_left ..)) Dpos.le).trans ?_
    norm_num [D,eq,pad,hc]
  rw [← abs_of_pos Dpos,← abs_mul,abs_le] at er
  constructor <;> linarith [a.lower,a.upper,er.1,er.2]

def raw (c a x z k : ℕ) :=
  if k ≤ c then a*x^k*read z k / D^(k+1) else 0

lemma mark_bounds {m c a x X l u k : ℕ} {y : ℝ}
    (hm : min m 11 = c) (hk : k ≤ 4) (b : Range (exp y) x X)
    (r : Range (rb m ((a:ℝ)/D) y (m-k)) (read l k) (read u k)) :
    Range (mark m ((a:ℝ)/D) y k) (raw c a x l k) (raw c a X u k + 1) := by
  have d := Dpos
  have dn : 0 < D := by decide
  unfold raw mark
  by_cases h : k ≤ c
  · rw [if_pos h,if_pos h,if_pos (show k ≤ m by omega)]
    have id : (D:ℝ)*((a/D)*exp y ^ k*rb m ((a:ℝ)/D) y (m-k)) =
        (a:ℝ)*(D*exp y)^k*(D*rb m ((a:ℝ)/D) y (m-k)) / (D:ℝ)^(k+1) := by
      rw [mul_pow,pow_succ]
      field_simp
    constructor <;> rw [id]
    · refine (Grid.floor_bounds _ _ (by positivity)).1.trans ?_
      push_cast
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        b.lower _) (by positivity)) r.lower (by positivity) (by positivity)
    · rw [Nat.cast_add,Nat.cast_one]
      refine le_trans ?_ (Grid.floor_bounds _ _ (by positivity)).2
      push_cast
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        b.upper _) (by positivity)) r.upper (mul_nonneg d.le r.nn) (by positivity)
  · rw [if_neg h,if_neg h,if_neg (show ¬ k ≤ m by omega)]
    constructor <;> simp

end KimPark.Sharp.Cert
