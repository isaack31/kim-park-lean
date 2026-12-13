import Conjectures.KPSpectrum

/-! Tilting a positive coefficient array by a factor at most one
preserves the first four moments. -/
noncomputable section
namespace KimPark.Sharp
open Real
set_option maxHeartbeats 1400000

lemma Weights.reweight (t : Weights) (p : Idx → ℝ)
    (lo : ∀ i, 0 ≤ p i) (hi : ∀ i, p i ≤ t.p i) :
    ∃ s : Weights, ∀ i, s.p i = p i := by
  have sm := Summable.of_nonneg_of_le lo hi t.mass.summable
  have times (w : Idx → ℝ) (hw : ∀ i, 0 ≤ w i) (h : Summable (fun i => t.p i*w i)) :
      Summable (fun i => p i*w i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (lo i) (hw i))
      (fun i => mul_le_mul_of_nonneg_right (hi i) (hw i)) h
  have s1 := times (fun i => i.2) (fun _ => by positivity) t.m1.summable
  have s2 := times (fun i => (i.2:ℝ)^2) (fun _ => by positivity) t.m2.summable
  have s3 := times (fun i => (i.2:ℝ)^3) (fun _ => by positivity) t.m3.summable
  have s4 := times (fun i => (i.2:ℝ)^4) (fun _ => by positivity) t.m4.summable
  exact ⟨⟨p,_,_,_,_,_,lo,sm.hasSum,s1.hasSum,s2.hasSum,s3.hasSum,s4.hasSum⟩,fun i => rfl⟩

lemma moments_mono {s t : Weights} (e : ∀ i, s.p i ≤ t.p i) :
    s.M ≤ t.M ∧ s.d₁ ≤ t.d₁ ∧ s.d₂ ≤ t.d₂ ∧ s.d₃ ≤ t.d₃ ∧ s.d₄ ≤ t.d₄ :=
  ⟨hasSum_le e s.mass t.mass,
    hasSum_le (fun i => mul_le_mul_of_nonneg_right (e i) (by positivity)) s.m1 t.m1,
    hasSum_le (fun i => mul_le_mul_of_nonneg_right (e i) (by positivity)) s.m2 t.m2,
    hasSum_le (fun i => mul_le_mul_of_nonneg_right (e i) (by positivity)) s.m3 t.m3,
    hasSum_le (fun i => mul_le_mul_of_nonneg_right (e i) (by positivity)) s.m4 t.m4⟩

lemma bounded_mass {f g : Idx → ℝ} {a : ℝ} (s : HasSum f a)
    (nn : ∀ i, 0 ≤ g i) (le : ∀ i, g i ≤ f i) :
    ∃ b, HasSum g b ∧ b ≤ a := by
  have h := (Summable.of_nonneg_of_le nn le s.summable).hasSum
  exact ⟨_,h,hasSum_le le h s⟩

def Down (s t : Weights) (h : ℝ) : Prop :=
  ∀ i, s.p i = t.p i * exp (-(i.2:ℝ)*h)

lemma down_exists (t : Weights) {h : ℝ} (p : 0 ≤ h) : ∃ s, Down s t h := by
  refine t.reweight _ (fun i => mul_nonneg (t.nonneg i) (exp_pos _).le) ?_
  intro i
  exact mul_le_of_le_one_right (t.nonneg i) (exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (by simp) p))

namespace Down
variable {s t : Weights} {h : ℝ} (d : Down s t h) (p : 0 ≤ h)
include d p

lemma mono (i : Idx) : s.p i ≤ t.p i := by
  rw [d i]
  exact mul_le_of_le_one_right (t.nonneg i) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by simp) p))

omit p in
lemma reverse (i : Idx) : s.p i * exp (i.2*h) = t.p i := by
  rw [d i,mul_assoc,← exp_add,neg_mul,neg_add_cancel,exp_zero,mul_one]

lemma slope : s.d₁*(1+h) ≤ t.d₁ := by
  refine hasSum_le ?_ (s.m1.mul_right _) t.m1
  intro i
  by_cases z : i.2 = 0
  · simp [z]
  have e : 1+h ≤ exp (i.2*h) := by
    have le : (1:ℝ) ≤ i.2 := by exact_mod_cast (show 1 ≤ i.2 by omega)
    nlinarith [add_one_le_exp (i.2*h)]
  conv_rhs => rw [← d.reverse i]
  rw [mul_right_comm (s.p i) (i.2:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (s.nonneg i)) (by positivity)

omit p in
lemma estimates :
    t.d₁-h*t.d₂ ≤ s.d₁ ∧ t.d₂-h*t.d₃ ≤ s.d₂ ∧
    h*s.d₂ ≤ t.d₁-s.d₁ ∧ s.M+h*s.d₁ ≤ t.M ∧
    t.M+t.d₁*(exp (-h)-1) ≤ s.M := by
  refine ⟨hasSum_le ?_ (t.m1.sub (t.m2.mul_left h)) s.m1,
    hasSum_le ?_ (t.m2.sub (t.m3.mul_left h)) s.m2,
    hasSum_le ?_ (s.m2.mul_left h) (t.m1.sub s.m1),
    hasSum_le ?_ (s.mass.add (s.m1.mul_left h)) t.mass,
    hasSum_le ?_ (t.mass.add (t.m1.mul_right _)) s.mass⟩
  · intro i
    rw [d i]
    have z := t.nonneg i
    linear_combination (t.p i*i.2) * add_one_le_exp (-(i.2:ℝ)*h)
  · intro i
    rw [d i]
    have z := t.nonneg i
    linear_combination (t.p i*(i.2:ℝ)^2) * add_one_le_exp (-(i.2:ℝ)*h)
  · intro i
    rw [← d.reverse i]
    have z := s.nonneg i
    linear_combination (s.p i*i.2) * add_one_le_exp (i.2*h)
  · intro i
    rw [← d.reverse i]
    have z := s.nonneg i
    linear_combination s.p i * add_one_le_exp (i.2*h)
  · intro i
    rw [d i,neg_mul,← mul_neg,exp_nat_mul]
    have z := t.nonneg i
    linear_combination t.p i * one_add_mul_sub_le_pow
      (show -1 ≤ exp (-h) by linarith [exp_pos (-h)]) i.2

end Down
end KimPark.Sharp
