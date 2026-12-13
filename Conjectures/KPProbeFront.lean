import Conjectures.KPSecants

/-! Isolate the first two weights at a small positive argument. -/
noncomputable section
namespace KimPark.Sharp.Cert
open Real Finset Set
set_option maxHeartbeats 2300000


def empty (i : Idx) : ℝ := if i.1 = 0 ∧ i.2 = 0 then 1 else 0
def base0 (m : ℕ) (s y : ℝ) :=
  probe m s y eps eps 0 - eps*val m s y 0
def base2 (m : ℕ) (s y : ℝ) :=
  100*probe m s y eps 0.01 0 - 99*probe m s y eps eps 0 - 0.01*val m s y 0

lemma first_estimate (i : Idx) :
    eps^i.1*eps^i.2 - eps ≤ empty i ∧
    100*(eps^i.1*(0.01:ℝ)^i.2) - 99*(eps^i.1*eps^i.2) - 0.01 ≤ firstTwo i := by
  have e : 0 < eps := by norm_num [eps]
  have u : eps ≤ 1 := by norm_num [eps]
  have f : 0 ≤ eps^i.1 * eps^i.2 := by positivity
  by_cases a : i.1 = 0
  · rw [a,pow_zero,one_mul,one_mul]
    by_cases b : i.2 ≤ 1
    · interval_cases h : i.2 <;> norm_num [firstTwo,empty,a,h,eps]
    have l : (0.01:ℝ)^i.2 ≤ eps :=
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.01) (by norm_num)
        (show 2 ≤ i.2 by omega)).trans_eq (by norm_num [eps])
    simp only [firstTwo,empty,if_neg (show ¬(i.1 = 0 ∧ i.2 ≤ 1) by omega),
      if_neg (show ¬(i.1 = 0 ∧ i.2 = 0) by omega)]
    have t := pow_le_of_le_one e.le u (show i.2 ≠ 0 by omega)
    unfold eps at *
    constructor <;> linarith [pow_nonneg e.le i.2]
  · have l := pow_le_of_le_one e.le u a
    have r := mul_le_mul l (pow_le_one₀ e.le u (n := i.2)) (by positivity) e.le
    have t := mul_le_mul l (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 0.01)
      (by norm_num) (n := i.2)) (by positivity) e.le
    simp only [firstTwo,empty,a,false_and,if_false]
    unfold eps at *
    constructor <;> linarith

variable {m : ℕ} {s y : ℝ} {t : Weights}

lemma AtRow.first (g : AtRow m s y t) :
    (∃ x, HasSum (fun i => t.p i*empty i) x ∧ base0 m s y ≤ x) ∧
    (∃ x, HasSum (fun i => t.p i*firstTwo i) x ∧ base2 m s y ≤ x) := by
  have p : 0 < eps := by norm_num [eps]
  have q : s*eps ≤ 0.25 := by unfold eps; linarith [g.pos,g.small]
  have a := g.sample p q p (by norm_num [eps])
  have b := g.sample p q (v := 0.01) (by norm_num) (by norm_num)
  rw [base0,base2,← g.exact.1]
  constructor
  · obtain ⟨x,h,_⟩ := bounded_mass (g := fun i => t.p i*empty i) t.mass
      (fun i => by have := t.nonneg i; dsimp only [empty]; split <;> positivity)
      (fun i => by dsimp only [empty]; split <;> simp [t.nonneg i])
    refine ⟨x,h,hasSum_le ?_ (a.sub (t.mass.mul_left eps)) h⟩
    intro i
    have := t.nonneg i
    linear_combination t.p i * (first_estimate i).1
  · obtain ⟨x,h,_⟩ := bounded_mass (g := fun i => t.p i*firstTwo i) t.mass
      (fun i => by have := t.nonneg i; dsimp only [firstTwo]; split <;> positivity)
      (fun i => by dsimp only [firstTwo]; split <;> simp [t.nonneg i])
    refine ⟨x,h,hasSum_le ?_ (((b.mul_left 100).sub (a.mul_left 99)).sub
      (t.mass.mul_left 0.01)) h⟩
    intro i
    have := t.nonneg i
    linear_combination t.p i * (first_estimate i).2

def margin (m : ℕ) (a c R d z : ℝ) :=
  (1-z)*(base0 m a c - cost m R d eps) + z*(base2 m a c - cost m R d 1)

lemma probe_front {r d z : ℝ} {b : Weights}
    (l : AtRow m s y b) (h : AtRow m r d t) (q : r*grow ≤ 0.25)
    (p : 0 ≤ z) (u : z ≤ 1) (w : 0 < margin m s y r d z) : FrontPositive b t z := by
  obtain ⟨⟨a,A,la⟩,⟨c,C,lc⟩⟩ := l.first
  obtain ⟨x,X,bx⟩ := h.charge_bound q (v := eps) (by norm_num [eps]) (by norm_num [eps])
  obtain ⟨v,V,bv⟩ := h.charge_bound q one_pos le_rfl
  have sm : Summable (front b t z) := by
    refine Summable.of_norm_bounded (b.mass.add V).summable ?_
    intro i
    have nn := b.nonneg i
    have tt := t.nonneg i
    have hh := mul_le_of_le_one_right nn u
    rw [Real.norm_eq_abs]
    unfold front charge
    split
    · split
      · simp [abs_of_nonneg nn]
      · split
        · simpa [abs_of_nonneg (mul_nonneg nn p)]
        · simpa using nn
    · rw [neg_mul,neg_mul,abs_neg,abs_of_nonneg (by split <;> positivity),one_pow]
      refine le_trans (mul_le_of_le_one_right (by positivity) (by split <;> linarith)) ?_
      linarith
  refine ⟨_,sm.hasSum,lt_of_lt_of_le w (le_trans ?_ (hasSum_le ?_
    (((A.sub X).mul_left (1-z)).add ((C.sub V).mul_left z)) sm.hasSum))⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub la bx) (by linarith))
      (mul_le_mul_of_nonneg_left (sub_le_sub lc bv) p)
  intro i
  have hh : 0 ≤ (1-z)*t.p i*((i.1:ℝ)+1)*eps^i.2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (t.nonneg _)) (by positivity))
      (pow_nonneg (by norm_num [eps]) _)
  by_cases e : i.1 = 0
  · simp only [charge,front,empty,firstTwo,e,if_true,true_and,mul_zero,sub_zero]
    split_ifs <;> first | omega | exact le_of_eq (by ring)
  · simp only [charge,front,empty,firstTwo,e,if_false,false_and,mul_zero,one_pow]
    split
    · rename_i k
      rw [k,pow_zero]
      exact le_of_eq (by ring)
    · linarith

end KimPark.Sharp.Cert
