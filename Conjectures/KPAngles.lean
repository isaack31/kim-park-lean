import Conjectures.KPJump
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Uniform trigonometric inequalities for the angular estimates. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
set_option maxHeartbeats 650000

private lemma increase {f d : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (d t) t)
    (pos : ∀ t, 0 ≤ t → 0 ≤ d t) {x : ℝ} (h : 0 ≤ x) : f 0 ≤ f x := by
  rcases h.eq_or_lt with e|e
  · rw [e]
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope f d e
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hp := pos t ht.1.le
  rw [eq,le_div_iff₀ (by linarith : 0 < x-0)] at hp
  linarith

lemma sine_lower {v : ℝ} (h : 0 ≤ v) : v - v^3/6 ≤ sin v := by
  have H := increase (fun t => (hasDerivAt_sin t).sub
    ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 6))) (by
      intro t _
      push_cast
      linarith [one_sub_sq_div_two_le_cos (x := t)]) h
  simp at H
  linarith

lemma cosine_deficit {v : ℝ} (h : 0 ≤ v) : v^2/2 - v^4/24 ≤ 1 - cos v := by
  have H := increase (fun t => ((hasDerivAt_cos t).const_sub 1).sub
    ((((hasDerivAt_id' t).pow 2).div_const 2).sub (((hasDerivAt_id' t).pow 4).div_const 24)))
    (by
      intro t ht
      push_cast
      linarith [sine_lower ht]) h
  simp at H
  linarith

lemma sine_fifth {x : ℝ} (p : 0 ≤ x) :
    sin x ≤ x - x^3/6 + x^5/120 := by
  have hd (t : ℝ) := (((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 6)).add
    (((hasDerivAt_id' t).pow 5).div_const 120)).sub (hasDerivAt_sin t)
  have H := increase hd (by
    intro t ht
    norm_num
    linarith only [cosine_deficit ht]) p
  simpa using H

lemma sin_shift (v : ℝ) {a : ℝ} (ha : 0 ≤ a) : sin v - a ≤ sin (v+a) := by
  have H := increase (fun t => ((hasDerivAt_sin _).comp t ((hasDerivAt_id' t).const_add v)).add
    (hasDerivAt_id' t)) (by
      intro t _
      linarith [neg_one_le_cos (v+t)]) ha
  simp [Function.comp_def] at H
  linarith

lemma sine_multiple (n : ℕ) {θ : ℝ} (h : 0 ≤ θ) (q : θ ≤ π) :
    |sin ((n:ℝ)*θ)| ≤ n * sin θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add,add_mul,one_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h q)]
    exact add_le_add (by nlinarith [abs_cos_le_one θ,abs_nonneg (sin (n*θ))])
      (by nlinarith [abs_cos_le_one (n*θ),sin_nonneg_of_nonneg_of_le_pi h q])

private lemma cos_between {u t : ℝ} (p : 0 ≤ u) (l : u ≤ t) (r : t ≤ 2*π-u) :
    cos t ≤ cos u := by
  rcases le_total t π with h|h
  · exact cos_le_cos_of_nonneg_of_le_pi p h l
  · rw [← cos_two_pi_sub t]
    exact cos_le_cos_of_nonneg_of_le_pi p (by linarith) (by linarith)

lemma angle_half {v : ℝ} (p : 0.5 ≤ v) (q : v ≤ π+0.36) : cos v ≤ 0.9 := by
  apply (cos_between (by norm_num : (0:ℝ) ≤ 0.5) p (by linarith [pi_gt_three])).trans
  linarith [cosine_deficit (by norm_num : (0:ℝ) ≤ 0.5)]

lemma angle_large {v : ℝ} (p : 0.7 ≤ v) (q : v ≤ π+0.36) : cos v ≤ 0.8 := by
  apply (cos_between (by norm_num : (0:ℝ) ≤ 0.7) p (by linarith [pi_gt_three])).trans
  linarith [cosine_deficit (by norm_num : (0:ℝ) ≤ 0.7)]

lemma shifted_deficit {v θ : ℝ} (h : 0 ≤ v) (p : 0 ≤ θ) (q : θ ≤ 0.5) :
    v^2/2-v^4/24 ≤ 1 - cos (θ+v) := by
  by_cases a : θ+v ≤ π
  · exact (cosine_deficit h).trans (sub_le_sub_left
      (cos_le_cos_of_nonneg_of_le_pi h a (by linarith)) _)
  by_cases b : v ≤ 3.5
  · have c := cos_between (show 0 ≤ π-π/3 by linarith [pi_pos])
      (show π-π/3 ≤ θ+v by linarith [pi_pos]) (by linarith [pi_gt_three])
    rw [cos_pi_sub,cos_pi_div_three] at c
    nlinarith [sq_nonneg (v^2-6)]
  · have d : 12 ≤ v^2 := by nlinarith
    nlinarith [cos_le_one (θ+v),mul_le_mul_of_nonneg_left d (sq_nonneg v)]

end KimPark.Sharp
