import Conjectures.KPNewtonValue
import Conjectures.KPStable

/-! A cycle of length k dilates the first index. Finite truncations give
an inequality. Letting both indices grow recovers the exact product. -/
noncomputable section
namespace KimPark.Sharp
open Finset Filter Topology
set_option maxHeartbeats 1300000

def row (v : ℕ → ℕ) (x : ℝ) (i : ℕ) := (v i:ℝ)*x^i
def valAt (v : ℕ → ℕ) (x : ℝ) := ∑' i, row v x i
def cutAt (v : ℕ → ℕ) (x : ℝ) (N : ℕ) := ∑ i ∈ range (N+1), row v x i
def slice (a b : ℕ → ℕ) (k n : ℕ) :=
  ∑ i ∈ range (n/k+1), a i * b (n-i*k)

lemma row_nn (a : ℕ → ℕ) {x : ℝ} (p : 0 ≤ x) (j : ℕ) : 0 ≤ row a x j := by
  unfold row; positivity

lemma cut_nn (a : ℕ → ℕ) {x : ℝ} (p : 0 ≤ x) (N : ℕ) : 0 ≤ cutAt a x N :=
  sum_nonneg (fun i _ => row_nn a p i)

lemma cut_le {a : ℕ → ℕ} {x : ℝ} (p : 0 ≤ x) (h : Summable (row a x)) (N : ℕ) :
    cutAt a x N ≤ valAt a x := h.sum_le_tsum _ (fun i _ => row_nn a p i)

lemma row_limit {a : ℕ → ℕ} {x : ℝ} (s : Summable (row a x)) :
    Tendsto (cutAt a x) atTop (𝓝 (valAt a x)) :=
  s.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

lemma sum_of_cuts {a : ℕ → ℕ} {x C : ℝ} (p : 0 ≤ x)
    (h : ∀ N, cutAt a x N ≤ C) : Summable (row a x) := by
  apply summable_of_sum_range_le (row_nn a p) (c := C)
  rintro (_|n)
  · simpa using (cut_nn a p 0).trans (h 0)
  · exact h n

private def triangle (k N : ℕ) :=
  ((range (N+1)) ×ˢ (range (N+1))).filter (fun u : ℕ × ℕ => u.1*k+u.2 ≤ N)

private lemma triangle_eq (a b : ℕ → ℕ) (x : ℝ) {k : ℕ} (p : 0 < k) (N : ℕ) :
    cutAt (slice a b k) x N =
      ∑ u ∈ triangle k N, row a (x^k) u.1 * row b x u.2 := by
  unfold cutAt row slice
  simp only [Nat.cast_sum,Nat.cast_mul,sum_mul]
  rw [sum_sigma' (range (N+1)) (fun n => range (n/k+1))
    (fun n i => (a i:ℝ) * b (n-i*k)*x^n)]
  refine sum_bij' (fun s _ => (s.2,s.1-s.2*k)) (fun u _ => ⟨u.1*k+u.2,u.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,i⟩ hi
    simp only [mem_sigma,mem_range,Nat.lt_succ_iff] at hi
    have e := (Nat.le_div_iff_mul_le p).mp hi.2
    have a1 := hi.2.trans (Nat.div_le_self n k)
    simp only [triangle,mem_filter,mem_product,mem_range]
    omega
  · rintro ⟨i,j⟩ h
    simp only [triangle,mem_filter,mem_product,mem_range] at h
    simp only [mem_sigma,mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le p]
    exact ⟨h.2,by omega⟩
  · rintro ⟨n,i⟩ hi
    simp only [mem_sigma,mem_range,Nat.lt_succ_iff] at hi
    simp [Nat.add_sub_of_le ((Nat.le_div_iff_mul_le p).mp hi.2)]
  · rintro ⟨i,j⟩ _
    simp
  · rintro ⟨n,i⟩ hi
    simp only [mem_sigma,mem_range,Nat.lt_succ_iff] at hi
    have e := (Nat.le_div_iff_mul_le p).mp hi.2
    change (a i:ℝ)*b (n-i*k)*x^n = (a i:ℝ)*(x^k)^i*((b (n-i*k):ℝ)*x^(n-i*k))
    rw [← pow_mul,Nat.mul_comm k i]
    conv_lhs => rw [show x^n = x^(i*k)*x^(n-i*k) by rw [← pow_add,Nat.add_sub_of_le e]]
    ring

private lemma rectangle (a b : ℕ → ℕ) (x : ℝ) (k N : ℕ) :
    cutAt a (x^k) N * cutAt b x N =
    ∑ u ∈ range (N+1) ×ˢ range (N+1), row a (x^k) u.1 * row b x u.2 := by
  simp only [cutAt,sum_product,sum_mul,mul_sum]
  rw [sum_comm]

lemma slice_cut (a b : ℕ → ℕ) {x : ℝ} (p : 0 ≤ x) {k : ℕ} (hk : 0 < k) (N : ℕ) :
    cutAt (slice a b k) x N ≤ cutAt a (x^k) N * cutAt b x N := by
  rw [triangle_eq a b x hk,rectangle]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
    mul_nonneg (row_nn a (pow_nonneg p _) _) (row_nn b p _))

lemma slice_value {a b : ℕ → ℕ} {x : ℝ} (p : 0 ≤ x) {k : ℕ} (hk : 0 < k)
    (sa : Summable (row a (x^k))) (sb : Summable (row b x)) :
    HasSum (row (slice a b k) x) (valAt a (x^k) * valAt b x) := by
  have up (N : ℕ) : cutAt (slice a b k) x N ≤ valAt a (x^k)*valAt b x :=
    (slice_cut a b p hk N).trans (mul_le_mul (cut_le (by positivity) sa N)
      (cut_le p sb N) (cut_nn _ p _) (tsum_nonneg (row_nn a (by positivity))))
  have sm := sum_of_cuts p up
  apply sm.hasSum_iff.mpr
  apply le_antisymm (le_of_tendsto (row_limit sm) (Eventually.of_forall up))
  apply le_of_tendsto ((row_limit sa).mul (row_limit sb))
  filter_upwards with N
  refine le_trans ?_ (cut_le p sm (N*k+N))
  rw [rectangle,triangle_eq a b x hk]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
    mul_nonneg (row_nn a (pow_nonneg p _) _) (row_nn b p _))
  rintro ⟨i,j⟩ h
  simp only [mem_product,mem_range,Nat.lt_succ_iff] at h
  simp only [triangle,mem_filter,mem_product,mem_range]
  have := Nat.mul_le_mul_right k h.1
  omega

end KimPark.Sharp
