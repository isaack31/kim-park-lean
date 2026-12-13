import Conjectures.KPFiniteTests

/-! A row at an arbitrary radius up to 1/4. It has a unique rescaling
law at smaller radii and at a slightly larger radius. -/
noncomputable section
namespace KimPark.Sharp.Cert
open Real Finset Set
set_option maxHeartbeats 2300000


structure AtRow (m : ℕ) (s y : ℝ) (t : Weights) : Prop where
  pos : 0 < s
  small : s ≤ 0.25
  gen : Generates m s 0 y t
  cap : ∀ i : Idx, m < i.2 → t.p i = 0

lemma exists_row (m : ℕ) {s : ℝ} (p : 0 < s) (q : s ≤ 0.25) (y : ℝ) :
    ∃ t, AtRow m s y t := by
  obtain ⟨t,c,g⟩ := ((U_positive m p.le q).add ((block_positive m y p.le q m).shift p.le)).collect
  refine ⟨t,p,q,?_,c⟩
  intro u v hu hv
  rw [Phi,zero_add,point_real]
  simpa only [monomial,Nat.cast_one,Complex.ofReal_mul,Complex.ofReal_exp] using g u v hu.le hv.le

variable {m : ℕ} {s y : ℝ} {t : Weights}

lemma AtRow.wide (g : AtRow m s y t) : Supported m (s/1.018) y t := by
  refine ⟨?_,g.cap⟩
  intro u v hu hv
  have e := g.gen u v hu hv
  rw [Phi,point_real,zero_add] at e
  rw [Phi,point_real,exp_add,exp_width,show s/1.018*(1.018*exp u) = s*exp u by ring]
  exact e

lemma outer_row (p : 0 < s) (q : s ≤ 0.243) (g : Supported m s y t) :
    AtRow m (s*1.018) y t := by
  refine ⟨by positivity,by linarith,?_,g.2⟩
  intro u v hu hv
  have e := g.1 u v hu hv
  rw [Phi,point_real,exp_add,exp_width,← mul_assoc] at e
  rw [Phi,point_real,zero_add]
  exact e

lemma inner (p : 0 < s) (q : s ≤ 0.243) (g : Supported m s y t)
    {b : Weights} (z : Along b t 0) : AtRow m s y b := by
  refine ⟨p,by linarith,z.down_gen width_pos.le ?_ le_rfl g.1,?_⟩
  · intro i; simp
  · intro i h; rw [z i,g.2 i h,zero_mul]

lemma AtRow.shrink (g : AtRow m s y t) {q v : ℝ}
    (pq : 0 < q) (lq : q ≤ 1) (pv : 0 < v) (lv : v ≤ 1) :
    ∃ e, AtRow m (s*q) (y+log v) e ∧ ∀ i, e.p i = t.p i*q^(i.1+1)*v^i.2 := by
  let c (i : Idx) := t.p i*q^(i.1+1)*v^i.2
  obtain ⟨e,h⟩ := t.reweight c (fun i => by have := t.nonneg i; unfold c; positivity)
    (fun i => (mul_le_of_le_one_right (mul_nonneg (t.nonneg i) (pow_nonneg pq.le _))
      (pow_le_one₀ pv.le lv)).trans (mul_le_of_le_one_right (t.nonneg i)
        (pow_le_one₀ pq.le lq)))
  refine ⟨e,⟨mul_pos g.pos pq,(mul_le_of_le_one_right g.pos.le lq).trans g.small,?_,?_⟩,h⟩
  · intro u w hu hw
    have d := g.gen (log q+u) (log v+w) (add_neg_of_nonpos_of_neg
      (log_nonpos pq.le lq) hu) (add_neg_of_nonpos_of_neg (log_nonpos pv.le lv) hw)
    rw [Phi,point_real,zero_add,exp_add,exp_log pq,← mul_assoc,← add_assoc] at d
    rw [Phi,point_real,zero_add]
    apply d.congr_fun
    intro i
    rw [h,mul_add _ (log q),mul_add _ (log v),exp_add,exp_add,
      show (i.1:ℝ)+1 = ↑(i.1+1) by simp]
    simp only [exp_nat_mul,exp_log pq,exp_log pv]
    unfold c
    congr 1
    ring
  · intro i hi; simp [h,c,g.cap i hi]

lemma AtRow.scale (g : AtRow m s y t) {q : ℝ} (pq : 0 < q) (hq : s*q ≤ 0.25) :
    ∃ e, AtRow m (s*q) y e ∧ ∀ i, e.p i = t.p i*q^(i.1+1) := by
  rcases le_total q 1 with a|a
  · simpa using g.shrink pq a (v := 1) one_pos le_rfl
  obtain ⟨e,l⟩ := exists_row m (mul_pos g.pos pq) hq y
  obtain ⟨b,hb,h⟩ := l.shrink (inv_pos.mpr pq) (inv_le_one_of_one_le₀ a) (v := 1) one_pos le_rfl
  have c : AtRow m s y b := by simpa [mul_assoc,pq.ne'] using hb
  have e' := unique_weights g.wide.1 c.wide.1 g.cap c.cap
  refine ⟨e,l,fun i => ?_⟩
  rw [e',h,one_pow,mul_one,inv_pow,inv_mul_cancel_right₀ (pow_ne_zero _ pq.ne')]

end KimPark.Sharp.Cert
