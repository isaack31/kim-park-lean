import Conjectures.KPWeightShift

/-! Estimates along a vertical line of real arguments a ≤ η. The sign
of each moment difference changes at a single integer. -/
noncomputable section
namespace KimPark.Sharp
open Real
set_option maxHeartbeats 1500000

namespace Down
variable {s t : Weights} {h : ℝ} (d : Down s t h) (p : 0 ≤ h)
include d p

private lemma sign (i : Idx) (w : ℝ) (k : ℕ)
    (lo : i.2 ≤ k → w ≤ 0) (hi : k < i.2 → 0 ≤ w) :
    s.p i*w ≤ t.p i*w*exp (-(k:ℝ)*h) := by
  rw [d i,mul_assoc,mul_assoc,mul_comm (exp _)]
  apply mul_le_mul_of_nonneg_left _ (t.nonneg i)
  rcases le_or_gt i.2 k with le | lt
  · have e : (i.2:ℝ) ≤ k := by exact_mod_cast le
    exact mul_le_mul_of_nonpos_left (exp_le_exp.mpr (by nlinarith)) (lo le)
  · have e : (k:ℝ) ≤ i.2 := by exact_mod_cast lt.le
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (hi lt)

lemma third (a : t.d₃ ≤ 11*t.d₁) : s.d₃ ≤ 11*s.d₁ := by
  apply sub_nonpos.mp
  refine le_trans (hasSum_le ?_ (s.m3.sub (s.m1.mul_left 11))
    ((t.m3.sub (t.m1.mul_left 11)).mul_right (exp (-(3:ℝ)*h))))
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) (exp_pos _).le)
  intro i
  have b := d.sign p i ((i.2:ℝ)*((i.2:ℝ)^2-11)) 3
  have u := Nat.cast_nonneg (α := ℝ) i.2
  have z := b (fun l => mul_nonpos_of_nonneg_of_nonpos u (by
    have e : (i.2:ℝ) ≤ 3 := by exact_mod_cast l
    nlinarith)) (fun l => mul_nonneg u (by
    have e : (4:ℝ) ≤ i.2 := by exact_mod_cast (show 4 ≤ i.2 by omega)
    nlinarith))
  push_cast at z
  linear_combination z

lemma fourth (a : t.d₄ ≤ 16*t.d₂) : s.d₄ ≤ 16*s.d₂ := by
  apply sub_nonpos.mp
  refine le_trans (hasSum_le ?_ (s.m4.sub (s.m2.mul_left 16))
    ((t.m4.sub (t.m2.mul_left 16)).mul_right (exp (-(4:ℝ)*h))))
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) (exp_pos _).le)
  intro i
  have b := d.sign p i ((i.2:ℝ)^2*((i.2:ℝ)^2-16)) 4
  have u := sq_nonneg (i.2:ℝ)
  have z := b (fun l => mul_nonpos_of_nonneg_of_nonpos u (by
    have e : (i.2:ℝ) ≤ 4 := by exact_mod_cast l
    nlinarith [Nat.cast_nonneg (α := ℝ) i.2])) (fun l => mul_nonneg u (by
    have e : (4:ℝ) ≤ i.2 := by exact_mod_cast l.le
    nlinarith))
  push_cast at z
  linear_combination z

lemma minimum {δ η : ℝ} (pδ : 0 ≤ δ) (qδ : δ ≤ 0.018) (hi : η ≤ 0.622)
    (m : η+0.55*δ ≤ t.M) (cap : t.d₁ ≤ 1+1.11*δ) :
    η-h ≤ s.M ∧ (s.M = η-h → h = 0 ∧ δ = 0) := by
  have nn : 0 ≤ s.M := s.mass.nonneg s.nonneg
  by_cases a : h ≤ η
  · have r : 1-h+h^2/4 ≤ exp (-h) := by
      have l := add_one_le_exp (-h/2)
      have e : exp (-h) = exp (-h/2)^2 := by
        rw [sq,← exp_add]; congr 1; ring
      rw [e]
      linarith only [pow_le_pow_left₀ (by linarith) l 2]
    have n := exp_le_one_iff.mpr (neg_nonpos.mpr p)
    have z := d.estimates.2.2.2.2
    have c := mul_le_mul_of_nonpos_right cap (sub_nonpos.mpr n)
    have k : η-h+0.5*δ+(h/2-1.11*δ)^2 ≤ s.M := by
      linarith only [m,z,c,r,pδ,mul_le_mul_of_nonneg_left qδ pδ,
        mul_nonneg pδ (sub_nonneg.mpr (add_one_le_exp (-h)))]
    constructor
    · linarith only [k,pδ,sq_nonneg (h/2-1.11*δ)]
    · intro he
      have : δ = 0 := by linarith only [k,pδ,he,sq_nonneg (h/2-1.11*δ)]
      exact ⟨by rw [this] at k; nlinarith, this⟩
  · exact ⟨by linarith, by intro he; linarith⟩

end Down
end KimPark.Sharp
