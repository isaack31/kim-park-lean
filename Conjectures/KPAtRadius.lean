import Conjectures.KPBlockValue
import Conjectures.KPMultisetValue
import Conjectures.KPFromReal

/-! Bootstrap convergence by vertex order. A nonnegative supersolution
bounds each cutoff, since the root consumes one vertex. The positive
coefficient estimates then pin the convergent sum to the critical value. -/
noncomputable section
namespace KimPark.Sharp
open Real Set Filter
set_option maxHeartbeats 1500000

def logForest (m : ℕ) (x : ℝ) :=
  valAt (canonical m).T x + cycleSum (B m m) x

lemma fixed_at_sum {m : ℕ} {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25)
    (sf : Summable (row (F m) x)) :
    U m x + x * block m x (logForest m x) m = ↑(logForest m x) := by
  have eq : valAt (F m) x = exp (logForest m x) := multiset_value p q sf
  have t : valAt (canonical m).T x = x*(block m x (logForest m x) m).re := by
    rw [Species.tree]
    change valAt (KPLower.Z (B m m)) x = _
    rw [tree_value (block_row_sum p sf le_rfl),block_value p q sf eq m le_rfl]
  rw [U_real,block_is_real,← Complex.ofReal_mul,← t,← Complex.ofReal_add,add_comm]
  rfl

lemma germ_at_sum {m : ℕ} {x : ℝ} (p : 0 ≤ x) (sf : Summable (row (F m) x)) :
    treesAt m x + U m x = ↑(logForest m x) := by
  have st := trees_summable p sf
  rw [Species.tree] at st
  change Summable (row (KPLower.Z (B m m)) x) at st
  rw [logForest,Species.tree,U_real,Complex.ofReal_add]
  change treesAt m x + _ = ↑(∑' j, row (KPLower.Z (B m m)) x j) + _
  rw [st.tsum_eq_zero_add]
  simp [treesAt,row,KPLower.Z,Complex.ofReal_tsum]

lemma supersolution_cuts {m : ℕ} {r η : ℝ} (p : 0 ≤ r) (q : r ≤ 0.25)
    (hη : 0 ≤ η) (h : cycleSum (B m m) r + r*(block m r η m).re ≤ η)
    (N : ℕ) : cutAt (F m) r N ≤ exp η := by
  induction N with
  | zero =>
    simpa [cutAt,row,F,Species.f0] using one_le_exp hη
  | succ N ih =>
    refine (multiset_cut p q m (N+1)).trans (exp_le_exp.mpr ?_)
    rw [Species.tree,tree_cut,add_comm]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (block_cut p q ih m) p)).trans h

private lemma zero_in_upper : (0:ℂ) ∈ upper := by
  simp [upper,Complex.mem_reProdIm,width_pos.le,pi_pos.le]

lemma Bounds.critical_mass {m : ℕ} {r η : ℝ} (b : Bounds m r η) :
    cycleSum (B m m) r + r*(block m r η m).re = η := by
  obtain ⟨t,d⟩ := b.rows 0 zero_in_upper η le_rfl
  have e := t.realPart (y := η) rfl
  simp only [phase,Complex.zero_im,Complex.ofReal_im,mul_zero,add_zero,cos_zero,mul_one] at e
  have u := t.mass.unique e
  simp only [Phi,point,Complex.exp_zero,mul_one,U_real,Complex.add_re,Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at u
  have up := d.size
  simp [excess] at up
  exact u.symm.trans (le_antisymm up d.minimum)

theorem Bounds.critical_sum {m : ℕ} {r η : ℝ} (b : Bounds m r η)
    (p : 0 ≤ r) (q : r ≤ 0.25) : HasSum (row (F m) r) (exp η) := by
  have h := supersolution_cuts p q (by linarith [b.low]) b.critical_mass.le
  have sf := sum_of_cuts p h
  have cap : valAt (F m) r ≤ exp η :=
    le_of_tendsto (row_limit sf) (Eventually.of_forall h)
  have ex : valAt (F m) r = exp (logForest m r) := multiset_value p q sf
  have lt := exp_le_exp.mp (ex.symm.trans_le cap)
  have f : Phi m r 0 (logForest m r) = ↑(logForest m r) := by
    simpa only [Phi,point,Complex.exp_zero,mul_one] using fixed_at_sum p q sf
  have eq : logForest m r = η := (b.real_fixed zero_in_upper rfl lt rfl f).1
  exact sf.hasSum_iff.mpr (ex.trans (congrArg exp eq))

end KimPark.Sharp
