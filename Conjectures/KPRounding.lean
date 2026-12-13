import Conjectures.KPEndpointDigits
import Conjectures.KPCycleBounds

/-! Relate the four integer tallies to the full repetition series. -/
noncomputable section
namespace KimPark.Sharp.Grid
open KPFinite Finset
set_option maxHeartbeats 1500000

lemma floor_bounds (u w : ℕ) (p : 0 < w) :
    (↑(u / w):ℝ) ≤ (u:ℝ)/w ∧ (u:ℝ)/w ≤ (↑(u / w):ℝ)+1 := by
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),add_mul,one_mul]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self u w, by exact_mod_cast
    (Nat.lt_div_mul_add (a := u) p).le⟩

lemma digit_bound (a k j : ℕ) (v : ℕ → ℕ) :
    let d := (digit a (v j) k j:ℝ)
    let t := scale * term v ((a:ℝ)/den) k j
    d ≤ t ∧ t ≤ d+1 := by
  have hp : 0 < den := by decide
  let n := (j+1)*(k+2)
  have e : (scale:ℝ) * term v ((a:ℝ)/den) k j =
      (↑(v j * scale * a^n):ℝ) / ↑((k+2)*den^n) := by
    rw [term,← pow_mul,div_pow]
    push_cast
    unfold n
    field_simp
  dsimp only
  rw [e]
  exact floor_bounds _ _ (by positivity)

lemma tally_sum (a : ℕ) (v : ℕ → ℕ) :
    (tally a v : ℝ) = ∑ k ∈ range 25, ∑ j ∈ range 56, (digit a (v j) k j:ℝ) := by
  simp only [tally,Counts.sum_eval,Nat.add_sub_cancel,Nat.cast_sum]

lemma rounding {a : ℕ} {v w : ℕ → ℕ} (same : ∀ j < 56, v j = w j) :
    let t := (scale:ℝ)*(∑ k ∈ range 25, ∑ j ∈ range 56, term v ((a:ℝ)/den) k j)
    (tally a w:ℝ) ≤ t ∧ t ≤ (tally a w:ℝ) + 1400 := by
  dsimp only
  rw [tally_sum]
  simp only [mul_sum]
  constructor
  · refine sum_le_sum fun k _ => sum_le_sum fun j hj => ?_
    rw [← same j (mem_range.mp hj)]
    exact (digit_bound a k j v).1
  · have e := sum_le_sum (s := range 25) (fun k _ =>
      sum_le_sum (s := range 56) (fun j hj => show
        (scale:ℝ) * term v ((a:ℝ)/den) k j ≤ (digit a (w j) k j:ℝ) + 1 from by
          rw [← same j (mem_range.mp hj)]
          exact (digit_bound a k j v).2))
    norm_num only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at e
    exact e

lemma enclosure {v w : ℕ → ℕ} (cap : ∀ j, v j ≤ 8^(j+1)) (same : ∀ j < 56, v j = w j)
    {a t : ℕ} (ha : (a:ℝ)/den ≤ 0.25) (eq : tally a w = t) :
    (t:ℝ)/scale ≤ cycleSum v ((a:ℝ)/den) ∧
      cycleSum v ((a:ℝ)/den) ≤ (t:ℝ)/scale + 0.00000000000001 := by
  have e := rounding (a := a) same
  have r := rectangle_error cap (by positivity : 0 ≤ (a:ℝ)/den) ha
  dsimp only at e r
  rw [eq] at e
  norm_num only [scale,Nat.cast_pow,Nat.cast_ofNat] at e ⊢
  constructor <;> linarith [r.1,r.2,e.1,e.2]

lemma unrestricted : Unbounded forest groups :=
  ⟨forest_start,(canonical 0).b0 0,fun j _ => forest_eq j, fun j _ => groups_eq j⟩

lemma packed_groups (j : ℕ) (hj : j < 56) : groups j = coeff bInf j :=
  (unrestricted.unique certifiedInf j (by unfold N; omega)).2

lemma packed_tail (j : ℕ) (hj : j < 56) : KPLower.tail forest j = coeff fInf (j+1) :=
  (unrestricted.unique certifiedInf (j+1) (by unfold N; omega)).1

end KimPark.Sharp.Grid
