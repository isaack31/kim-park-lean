import Conjectures.KPExpansion

/-! A row at an arbitrary radius up to 1/4. All rows used in a box
are restrictions of a single expansion at the largest sampled radius. -/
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


lemma AtRow.outer (g : AtRow m (s*1.018) y t) : Generates m s width y t := by
  intro u v hu hv
  have e := g.gen u v hu hv
  rw [Phi,point_real,zero_add] at e
  rw [Phi,point_real,exp_add,exp_width,← mul_assoc]
  exact e

lemma AtRow.inner (g : AtRow m (s*1.018) y t) (p : 0 < s) :
    ∃ b, AtRow m s y b ∧ Along b t 0 := by
  obtain ⟨b,e⟩ := along_exists t width_pos.le
  refine ⟨b,⟨p,by linarith [g.small],e.down_gen width_pos.le ?_ le_rfl g.outer,?_⟩,e⟩
  · intro i; simp
  · intro i h; rw [e i,g.cap i h,zero_mul]

lemma AtRow.smaller (g : AtRow m s y t) {r z : ℝ} (p : 0 < r)
    (le : r ≤ s) (h : z ≤ y) : ∃ b, AtRow m r z b ∧ ∀ i, b.p i ≤ t.p i := by
  have q := (div_le_one g.pos).mpr le
  have v := exp_le_one_iff.mpr (sub_nonpos.mpr h)
  obtain ⟨b,row,e⟩ := g.shrink (div_pos p g.pos) q (exp_pos _) v
  rw [mul_div_cancel₀ _ g.pos.ne',log_exp,show y+(z-y) = z by ring] at row
  refine ⟨b,row,fun i => ?_⟩
  rw [e, mul_assoc]
  exact mul_le_of_le_one_right (t.nonneg i) (mul_le_one₀
    (pow_le_one₀ (div_pos p g.pos).le q) (by positivity) (pow_le_one₀ (exp_pos _).le v))

def Scales (m : ℕ) (s y : ℝ) (t : Weights) (q : ℝ) : Prop :=
  ∃ e, AtRow m (s*q) y e ∧ ∀ i, e.p i = t.p i*q^(i.1+1)

lemma AtRow.scales (g : AtRow m s y t) {q : ℝ} (p : 0 < q) (h : q ≤ 1) :
    Scales m s y t q := by
  simpa [Scales] using g.shrink p h (v := 1) one_pos le_rfl

abbrev grow : ℝ := 1.01

/-- Start at the enlarged radius and shrink once. This supplies the
upward comparison as an identity without a uniqueness theorem. -/
lemma outer_sample (m : ℕ) {s y : ℝ} (p : 0 < s) (q : s*grow ≤ 0.25) :
    ∃ t, AtRow m s y t ∧ Scales m s y t grow := by
  have pos : 0 < grow := by norm_num [grow]
  obtain ⟨e,l⟩ := exists_row m (mul_pos p pos) q y
  obtain ⟨t,row,h⟩ := l.scales (inv_pos.mpr pos) (inv_le_one_of_one_le₀ (by norm_num [grow]))
  rw [mul_inv_cancel_right₀ pos.ne'] at row
  refine ⟨t,row,e,l,fun i => ?_⟩
  rw [h,inv_pow,inv_mul_cancel_right₀ (pow_ne_zero _ pos.ne')]

end KimPark.Sharp.Cert
