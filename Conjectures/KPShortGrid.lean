import Conjectures.KPMarking
import Conjectures.KPRounding

/-! Integer enclosures for repeated cycles at every test radius.
Each omitted small monomial costs at most one unit on the grid.
The cap on the original counts also covers both infinite tails. -/
noncomputable section
namespace KimPark.Sharp.Cert
open Real Finset Set
set_option maxHeartbeats 2300000

open KPFinite Grid

def D : ℕ := 10^15

lemma Dpos : 0 < (D:ℝ) := by norm_num [D]

def read (w i : ℕ) := (w >>> (192*i)) % (1 <<< 192)

structure Encloses (v : ℕ → ℕ) (l u : ℕ) : Prop where
  cap : ∀ j, v j ≤ 8^(j+1)
  lo : ∀ j < 56, read l j ≤ v j
  hi : ∀ j < 56, v j ≤ read u j

def cell (a w k j : ℕ) : ℕ :=
  if 50 ≤ (2*k+1)*(j+1) then 0 else
    let n := (j+1)*(k+2)
    read w j * D * a^n / ((k+2)*D^n)

def layer (a w k : ℕ) : ℕ := evalSum (fun j => cell a w k (j-1)) 56
def full (a w : ℕ) : ℕ := evalSum (fun i => layer a w (i-1)) 25

lemma omit_cell {s : ℝ} (p : 0 ≤ s) (q : s ≤ 0.25)
    {v : ℕ → ℕ} (h : ∀ j, v j ≤ 8^(j+1)) (k j : ℕ) (cut : 50 ≤ (2*k+1)*(j+1)) :
    (D:ℝ)*term v s k j ≤ 1 := by
  have t : term v s k j ≤ (1/2:ℝ)^50 := by
    refine (div_le_self (by positivity : 0 ≤ (v j:ℝ)*(s^(j+1))^(k+2))
      (show (1:ℝ) ≤ k+2 by linarith [Nat.cast_nonneg (α := ℝ) k])).trans ?_
    have l : 8*s^(k+2) ≤ (1/2:ℝ)^(2*k+1) := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p q _) (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
      rw [pow_add,pow_add,pow_mul,show (1/2:ℝ)^2 = 0.25 by norm_num]
      ring
    refine le_trans (mul_le_mul_of_nonneg_right
      (show (v j:ℝ) ≤ 8^(j+1) by exact_mod_cast h j) (by positivity)) ?_
    rw [← pow_mul,mul_comm (j+1) (k+2),pow_mul,← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) l _).trans (by
      rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) cut)
  exact (mul_le_mul_of_nonneg_left t Dpos.le).trans (by norm_num [D])

lemma cell_bound {a l u : ℕ} {v : ℕ → ℕ} (e : Encloses v l u)
    (q : (a:ℝ)/D ≤ 0.25) (k j : ℕ) (hj : j < 56) :
    (cell a l k j:ℝ) ≤ D*term v ((a:ℝ)/D) k j ∧
      (D:ℝ)*term v ((a:ℝ)/D) k j ≤ (cell a u k j:ℝ) + 1 := by
  have dp := Dpos
  unfold cell
  split
  · rename_i cut
    push_cast
    rw [zero_add]
    exact ⟨by unfold term; positivity,omit_cell (by positivity) q e.cap k j cut⟩
  let n := (j+1)*(k+2)
  have f : (D:ℝ)*term v ((a:ℝ)/D) k j =
      ((v j * D * a^n : ℕ):ℝ) / ↑((k+2)*D^n) := by
    rw [term,← pow_mul,div_pow]
    push_cast
    unfold n
    field_simp
  rw [f]
  have dp' : 0 < D := by decide
  have r := floor_bounds (v j * D * a^n) ((k+2)*D^n) (by positivity)
  have mono' {x y : ℕ} (le : x ≤ y) :
      ((x*D*a^n / ((k+2)*D^n) : ℕ):ℝ) ≤ ↑(y*D*a^n / ((k+2)*D^n)) :=
    Nat.cast_le.mpr (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)))
  exact ⟨(mono' (e.lo j hj)).trans r.1,r.2.trans (add_le_add_right (mono' (e.hi j hj)) 1)⟩

lemma layer_bound {a l u : ℕ} {v : ℕ → ℕ} (e : Encloses v l u)
    (q : (a:ℝ)/D ≤ 0.25) (k : ℕ) :
    (layer a l k:ℝ) ≤ D * level v ((a:ℝ)/D) k ∧
      (D:ℝ)*level v ((a:ℝ)/D) k ≤ (layer a u k:ℝ) + 57 := by
  have dp := Dpos
  have p : 0 ≤ (a:ℝ)/D := by positivity
  have b := tail_bound (level_sum e.cap p q k) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (by intro i; unfold term; positivity) (term_cap e.cap p q k) 56
  have z := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (n := k)
  have z' : (D:ℝ)*(level v ((a:ℝ)/D) k - ∑ j ∈ range 56, term v ((a:ℝ)/D) k j) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left b.2 dp.le).trans ?_
    unfold D
    norm_num
    linarith
  have L := sum_le_sum (s := range 56) (fun j hj => (cell_bound e q k j (mem_range.mp hj)).1)
  have U := sum_le_sum (s := range 56) (fun j hj => (cell_bound e q k j (mem_range.mp hj)).2)
  rw [← mul_sum] at L
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at U
  simp only [layer,Counts.sum_eval,Nat.add_sub_cancel,Nat.cast_sum]
  exact ⟨L.trans (mul_le_mul_of_nonneg_left (sub_nonneg.mp b.1) dp.le),by
    norm_num at U; linarith⟩

lemma full_bound {a l u : ℕ} {v : ℕ → ℕ} (e : Encloses v l u)
    (q : (a:ℝ)/D ≤ 0.25) :
    (full a l:ℝ) ≤ D * cycleSum v ((a:ℝ)/D) ∧
      (D:ℝ)*cycleSum v ((a:ℝ)/D) ≤ (full a u:ℝ) + 1430 := by
  have dp := Dpos
  have p : 0 ≤ (a:ℝ)/D := by positivity
  have b := tail_bound (full_sum e.cap p q) (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num) (level_nn p) (c := 1) (by simpa using level_cap e.cap p q) 25
  have z := mul_le_mul_of_nonneg_left b.2 dp.le
  have L := sum_le_sum (s := range 25) (fun k _ => (layer_bound e q k).1)
  have U := sum_le_sum (s := range 25) (fun k _ => (layer_bound e q k).2)
  rw [← mul_sum] at L
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at U
  simp only [full,Counts.sum_eval,Nat.add_sub_cancel,Nat.cast_sum]
  exact ⟨L.trans (mul_le_mul_of_nonneg_left (sub_nonneg.mp b.1) dp.le),by
    unfold D at z U ⊢; norm_num at z U ⊢; linarith⟩

end KimPark.Sharp.Cert
