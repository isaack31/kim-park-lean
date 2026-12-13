import Conjectures.KPWeightShift
import Conjectures.KPRealRows

/-! Interpolate between the inner and outer radii by a chord in
δ = exp x − 1. Every individual monomial has a positive integer degree. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
set_option maxHeartbeats 1500000

def Along (s t : Weights) (x : ℝ) : Prop :=
  ∀ i, s.p i = t.p i * exp (((i.1:ℝ)+1)*(x-width))

lemma along_exists (t : Weights) {x : ℝ} (p : x ≤ width) : ∃ s, Along s t x := by
  refine t.reweight _ (fun i => mul_nonneg (t.nonneg i) (exp_pos _).le) ?_
  intro i
  exact mul_le_of_le_one_right (t.nonneg i) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr p)))

lemma Along.down_gen {m : ℕ} {r x η a : ℝ} {e s t : Weights}
    (d : Along e t x) (q : x ≤ width) (k : Down s e (η-a)) (h : a ≤ η)
    (g : Generates m r width η t) : Generates m r x a s := by
  intro u v hu hv
  have sm := g (x-width+u) (a-η+v) (by linarith) (by linarith)
  rw [show width+(x-width+u) = x+u by ring,show η+(a-η+v) = a+v by ring] at sm
  apply sm.congr_fun
  intro i
  rw [k i,d i,show -(i.2:ℝ)*(η-a) = i.2*(a-η) by ring,mul_add _ (x-width),
    mul_add _ (a-η),exp_add,exp_add]
  congr 1
  ring

lemma chord_exp {x : ℝ} (h : x ∈ Icc 0 width) (n : ℕ) :
    (exp (n*x)-1)*0.018 ≤ (exp (n*width)-1)*excess x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : exp (n*x) ≤ exp (n*width) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _))
    have v := mul_le_mul_of_nonneg_right e (excess_range h).1
    rw [Nat.cast_succ,add_mul,one_mul,exp_add,add_mul,one_mul,exp_add,exp_width]
    unfold excess at *
    linarith

namespace Along
variable {b e t : Weights} {x : ℝ} (d : Along e t x) (h : x ∈ Icc 0 width)
include d h

lemma scale_le (i : Idx) : e.p i ≤ t.p i*exp (x-width) := by
  rw [d i]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) i.1)
      (sub_nonpos.mpr h.2)])) (t.nonneg i)

lemma upper (i : Idx) : e.p i ≤ t.p i :=
  (d.scale_le h i).trans (mul_le_of_le_one_right (t.nonneg i)
    (exp_le_one_iff.mpr (sub_nonpos.mpr h.2)))

omit h in
lemma from_base (z : Along b t 0) (i : Idx) :
    e.p i = b.p i * exp (((i.1:ℝ)+1)*x) := by
  rw [d i,z i,mul_assoc,← exp_add]
  congr 2
  ring

lemma lower (z : Along b t 0) (i : Idx) : b.p i * exp x ≤ e.p i := by
  rw [d.from_base z i]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.1) h.1])) (b.nonneg i)

lemma chord (z : Along b t 0) (i : Idx) :
    (e.p i-b.p i)*0.018 ≤ (t.p i-b.p i)*excess x := by
  have a : Along t t width := by intro j; simp
  rw [d.from_base z i]
  conv_rhs => rw [a.from_base z i]
  have u := chord_exp h (i.1+1)
  rw [Nat.cast_succ] at u
  have := b.nonneg i
  linear_combination b.p i * u

lemma interpolate (z : Along b t 0) :
    b.M*exp x ≤ e.M ∧ b.d₁*exp x ≤ e.d₁ ∧
    (e.M-b.M)*0.018 ≤ (t.M-b.M)*excess x ∧
    (e.d₁-b.d₁)*0.018 ≤ (t.d₁-b.d₁)*excess x := by
  refine ⟨hasSum_le (d.lower h z) (b.mass.mul_right _) e.mass,
    hasSum_le ?_ (b.m1.mul_right _) e.m1,
    hasSum_le (d.chord h z) ((e.mass.sub b.mass).mul_right _)
      ((t.mass.sub b.mass).mul_right _),
    hasSum_le ?_ ((e.m1.sub b.m1).mul_right _) ((t.m1.sub b.m1).mul_right _)⟩
  · intro i
    linear_combination (i.2:ℝ) * d.lower h z i
  · intro i
    linear_combination (i.2:ℝ) * d.chord h z i

lemma leading_square {l : ℝ}
    (a : HasSum (fun i => if i.1 = 0 then t.p i*(i.2:ℝ)^2 else 0) l)
    (le : 0.957*t.d₂ ≤ l) :
    ∃ r, HasSum (fun i => if i.1 = 0 then e.p i*(i.2:ℝ)^2 else 0) r ∧ 0.957*e.d₂ ≤ r := by
  refine ⟨l*exp (x-width),?_,?_⟩
  · apply (a.mul_right _).congr_fun
    intro i
    split
    · rename_i h0
      rw [d i,h0,Nat.cast_zero,zero_add,one_mul,mul_right_comm]
    · simp
  · have cap : e.d₂ ≤ t.d₂*exp (x-width) := by
      refine hasSum_le ?_ e.m2 (t.m2.mul_right _)
      intro i
      rw [mul_right_comm (t.p i)]
      exact mul_le_mul_of_nonneg_right (d.scale_le h i) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_right le (exp_pos (x-width)).le]

end Along
end KimPark.Sharp
