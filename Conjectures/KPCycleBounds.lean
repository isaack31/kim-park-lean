import Conjectures.KPUnlimited

/-! Uniform geometric bounds in both indices of the unrestricted
repetition series, with explicit truncation errors for the endpoints. -/
noncomputable section
namespace KimPark.Sharp.Grid
open Finset Real Set
set_option maxHeartbeats 1500000

def term (v : ℕ → ℕ) (x : ℝ) (k j : ℕ) :=
  (v j:ℝ)*(x^(j+1))^(k+2)/(k+2:ℝ)

def level (v : ℕ → ℕ) (x : ℝ) (k : ℕ) := repetition v x k / (k+2:ℝ)

lemma tail_bound {f : ℕ → ℝ} {a q c : ℝ} (s : HasSum f a)
    (p : 0 ≤ q) (h : q < 1) (nn : ∀ i, 0 ≤ f i) (cap : ∀ i, f i ≤ c*q^i) (n : ℕ) :
    0 ≤ a - ∑ i ∈ range n, f i ∧
    a - ∑ i ∈ range n, f i ≤ c * q^n * (1-q)⁻¹ := by
  have t := (hasSum_nat_add_iff' n).mpr s
  refine ⟨(sub_nonneg.mpr (s.summable.sum_le_tsum _ (fun i _ => nn i) |>.trans_eq s.tsum_eq)),hasSum_le ?_ t ((hasSum_geometric_of_lt_one p h).mul_left _)⟩
  intro i
  rw [mul_assoc,← pow_add,add_comm n]
  exact cap (i+n)

variable {v : ℕ → ℕ} (h : ∀ j, v j ≤ 8^(j+1))
include h

lemma term_cap {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) (k j : ℕ) :
    term v x k j ≤ (1/4:ℝ)^k * (1/2) * (1/2)^j := by
  have a : 8*x^2 ≤ 1/2 := by nlinarith
  unfold term
  refine (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans ?_
  calc
    _ ≤ (8:ℝ)^(j+1) * (x^(j+1))^(k+2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h j) (by positivity)
    _ = x^((j+1)*k) * (8*x^2)^(j+1) := by
      rw [mul_pow,← pow_mul,← pow_mul,mul_left_comm,← pow_add]
      congr 2
      ring
    _ ≤ (1/4:ℝ)^k * (1/2)^(j+1) := mul_le_mul
      ((pow_le_pow_of_le_one p (by linarith) (by nlinarith : k ≤ (j+1)*k)).trans
        (pow_le_pow_left₀ p (by linarith) k))
      (pow_le_pow_left₀ (by positivity) a _) (by positivity) (by positivity)
    _ = _ := by rw [pow_succ]; ring

lemma level_sum {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) (k : ℕ) :
    HasSum (term v x k) (level v x k) := (repeat_inner h p q k).div_const _

lemma level_cap {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) (k : ℕ) :
    level v x k ≤ (1/4:ℝ)^k := by
  have b := hasSum_le (term_cap h p q k) (level_sum h p q k)
    ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _)
  convert b using 1
  ring

omit h in
lemma level_nn {x : ℝ} (p : 0 ≤ x) (k : ℕ) : 0 ≤ level v x k :=
  div_nonneg (tsum_nonneg fun _ => by positivity) (by positivity)

lemma full_sum {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) :
    HasSum (level v x) (cycleSum v x) :=
  (Summable.of_nonneg_of_le (level_nn p) (level_cap h p q)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))).hasSum

lemma rectangle_error {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) :
    let a := ∑ k ∈ range 25, ∑ j ∈ range 56, term v x k j
    a ≤ cycleSum v x ∧ cycleSum v x ≤ a + 0.000000000000005 := by
  have t := tail_bound (full_sum h p q) (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (level_nn p) (c := 1) (by simpa using level_cap h p q) 25
  have err (k : ℕ) : 0 ≤ level v x k - ∑ j ∈ range 56, term v x k j ∧
      level v x k - ∑ j ∈ range 56, term v x k j ≤ (1/2:ℝ)^56 := by
    have e := tail_bound (level_sum h p q k) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (by intro i; unfold term; positivity) (term_cap h p q k) 56
    refine ⟨e.1,e.2.trans ?_⟩
    have l := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (n := k)
    linarith
  have a := sum_nonneg (s := range 25) (fun k _ => (err k).1)
  have b := sum_le_sum (s := range 25) (fun k _ => (err k).2)
  rw [sum_sub_distrib] at a b
  rw [sum_const,card_range,nsmul_eq_mul] at b
  dsimp only
  constructor <;> linarith [t.1,t.2]

end KimPark.Sharp.Grid
