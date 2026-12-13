import Conjectures.KPCycleBounds
import Conjectures.KPInterval

/-! Continuity of the auxiliary series and inversion of t ↦ t − exp(−t).
This reduces the unrestricted characteristic equations to one crossing. -/
noncomputable section
namespace KimPark.Sharp.Grid
open Real Set
set_option maxHeartbeats 1500000

lemma cycle_cont {v : ℕ → ℕ} (h : ∀ j, v j ≤ 8^(j+1)) :
    ContinuousOn (cycleSum v) (Icc 0 0.25) := by
  have hc (k : ℕ) : ContinuousOn (fun x => level v x k) (Icc 0 0.25) := by
    have d : ContinuousOn (fun x => ∑' j, term v x k j) (Icc 0 0.25) := by
      refine continuousOn_tsum (f := fun j x => term v x k j)
        (by intro j; unfold term; fun_prop)
        ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num)).mul_left ((1/4:ℝ)^k*(1/2))) ?_
      intro j x hx
      have p := hx.1
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ term v x k j by unfold term; positivity)]
      exact term_cap h p hx.2 k j
    exact d.congr fun x hx => (level_sum h hx.1 hx.2 k).tsum_eq.symm
  refine continuousOn_tsum (f := fun k x => level v x k) hc
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)) ?_
  intro k x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (level_nn hx.1 k)]
  exact level_cap h hx.1 hx.2 k

lemma cycle_mono {v : ℕ → ℕ} (h : ∀ j, v j ≤ 8^(j+1)) :
    MonotoneOn (cycleSum v) (Icc 0 0.25) := by
  intro x hx y hy le
  refine hasSum_le ?_ (full_sum h hx.1 hx.2) (full_sum h hy.1 hy.2)
  intro k
  refine hasSum_le ?_ (level_sum h hx.1 hx.2 k) (level_sum h hy.1 hy.2 k)
  intro j
  unfold term
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg hx.1 _) (pow_le_pow_left₀ hx.1 le _) _)
    (Nat.cast_nonneg _)) (by positivity)

def gap (t : ℝ) := t - exp (-t)

lemma gap_strict : StrictMono gap := by
  intro a b h
  unfold gap
  linarith [exp_le_exp.mpr (neg_le_neg h.le)]

lemma root_exists (u : ℝ) : ∃ t, gap t = u := by
  have le : u ≤ max 0 u := le_max_right _ _
  have p : 0 ≤ max 0 u := le_max_left _ _
  have z := exp_le_one_iff.mpr (show -(max 0 u+1) ≤ 0 by linarith)
  have h : u ∈ Icc (gap u) (gap (max 0 u+1)) :=
    ⟨sub_le_self _ (exp_pos _).le,by unfold gap; linarith⟩
  obtain ⟨z,_,e⟩ := intermediate_value_Icc (show u ≤ max 0 u+1 by linarith)
    (f := gap) (by unfold gap; fun_prop) h
  exact ⟨z,e⟩

def rootVal (u : ℝ) := (root_exists u).choose
lemma root_eq (u : ℝ) : gap (rootVal u) = u := (root_exists u).choose_spec
lemma root_mono : Monotone rootVal := by
  intro a b e
  apply gap_strict.le_iff_le.mp
  rwa [root_eq,root_eq]

lemma root_cont : Continuous rootVal := by
  have le (a b : ℝ) (h : a ≤ b) : rootVal b - rootVal a ≤ b-a := by
    have ha := root_eq a
    have hb := root_eq b
    unfold gap at ha hb
    linarith [exp_le_exp.mpr (neg_le_neg (root_mono h))]
  apply Metric.continuous_iff.mpr
  intro b ε he
  refine ⟨ε,he,?_⟩
  intro a h
  rw [Real.dist_eq] at h ⊢
  rcases le_total a b with hab|hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h
    rw [abs_of_nonpos (sub_nonpos.mpr (root_mono hab))]
    linarith [le a b hab]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)] at h
    rw [abs_of_nonneg (sub_nonneg.mpr (root_mono hba))]
    exact (le b a hba).trans_lt h

def height (x : ℝ) := rootVal (cycleSum groups x)
def crossing (x : ℝ) :=
  x * exp (height x) * exp (exp (height x) - 1 + cycleSum (KPLower.tail forest) x)

lemma crossing_cont : ContinuousOn crossing (Icc 0 0.25) := by
  have hc : ContinuousOn height (Icc 0 0.25) :=
    root_cont.comp_continuousOn (cycle_cont group_cap)
  have he := continuous_exp.comp_continuousOn hc
  exact (continuousOn_id.mul he).mul (continuous_exp.comp_continuousOn
    ((he.sub continuousOn_const).add (cycle_cont tail_cap)))

lemma critical_of_crossing {x : ℝ} (e : crossing x = 1) : ScalarCritical x (height x) := by
  refine ⟨(root_eq _).symm,?_⟩
  apply mul_left_cancel₀ (exp_pos (height x)).ne'
  rw [← mul_assoc,mul_comm (exp (height x)) x,← exp_add,add_neg_cancel,exp_zero]
  exact e

end KimPark.Sharp.Grid
