import Conjectures.KPAuxSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Holomorphic cycle series of the actual finite-palette counts.
The disc of radius .26 strictly contains the annuli used below. -/
noncomputable section
namespace KimPark.Sharp
open Set
open scoped ComplexConjugate
set_option maxHeartbeats 850000

def smallDisc := {z : ℂ | ‖z‖ < 0.26}
lemma discOpen : IsOpen smallDisc := isOpen_lt continuous_norm continuous_const

def sectorTerm (b : ℕ → ℕ) (k j : ℕ) (z : ℂ) := (b j : ℂ)*(z^(j+1))^(k+2)
def repeatAt (b : ℕ → ℕ) (k : ℕ) (z : ℂ) := ∑' j, sectorTerm b k j z
def U (m : ℕ) (z : ℂ) := ∑' k : ℕ, repeatAt (B m m) k z / (k+2:ℂ)
def smallForest (m k : ℕ) (z : ℂ) := 1 + repeatAt (fun j => F m (j+1)) k z

theorem finite_majorant (m j : ℕ) : B m m j ≤ 8^(j+1) :=
  (finite_le_diag m j).trans ((groups_le_next j).trans (majorant _))

theorem forest_majorant (m j : ℕ) : F m j ≤ 8^j := by
  have h := (mono (Nat.le_max_left m j) j).1
  rw [(diagonal _ j (Nat.le_max_right m j)).1] at h
  exact h.trans (majorant j)

private lemma geometric (k : ℕ) :
    HasSum (fun j : ℕ => (0.55:ℝ)^(j+1)*0.26^k) (11/9 * 0.26^k) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 0.55) (by norm_num)).mul_right 0.55
  norm_num at h
  simp_rw [pow_succ]
  rw [show (0.55:ℝ) = 11/20 by norm_num]
  exact h.mul_right _

private lemma term_le {b : ℕ → ℕ} (h : ∀ j, b j ≤ 8^(j+1))
    (k j : ℕ) (z : ℂ) (p : z ∈ smallDisc) :
    ‖sectorTerm b k j z‖ ≤ (0.55:ℝ)^(j+1)*0.26^k := by
  change ‖z‖ < 0.26 at p
  simp only [sectorTerm,norm_mul,Complex.norm_natCast,norm_pow]
  calc
    _ ≤ (8:ℝ)^(j+1)*(‖z‖^(j+1))^(k+2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h j) (by positivity)
    _ = (8*‖z‖^2)^(j+1)*‖z‖^((j+1)*k) := by
      rw [mul_pow,← pow_mul,← pow_mul,mul_assoc,← pow_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg z]) _)
      ((pow_le_pow_of_le_one (norm_nonneg z) (by linarith) (by nlinarith : k ≤ (j+1)*k)).trans
        (pow_le_pow_left₀ (norm_nonneg z) p.le k)) (by positivity) (by positivity)

lemma repeat_analytic {b : ℕ → ℕ} (h : ∀ j, b j ≤ 8^(j+1)) (k : ℕ) :
    DifferentiableOn ℂ (repeatAt b k) smallDisc :=
  Complex.differentiableOn_tsum_of_summable_norm (F := sectorTerm b k)
    (geometric k).summable (by intro j; unfold sectorTerm; fun_prop) discOpen (term_le h k)

lemma smallForest_analytic (m k : ℕ) : DifferentiableOn ℂ (smallForest m k) smallDisc :=
  differentiableOn_const _ |>.add (repeat_analytic (b := fun j => F m (j+1))
    (fun j => forest_majorant m (j+1)) k)

private lemma cycleGeom : HasSum (fun k : ℕ => (11/18:ℝ)*0.26^k) (11/18*(1-0.26)⁻¹) :=
  (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma cycleTerm_le (m k : ℕ) (z : ℂ) (p : z ∈ smallDisc) :
    ‖repeatAt (B m m) k z / (k+2:ℂ)‖ ≤ 11/18 * 0.26^k := by
  rw [norm_div,show ‖(k+2:ℂ)‖ = (k+2:ℝ) by
    simpa [abs_of_nonneg (by positivity : 0 ≤ (k+2:ℝ))] using Complex.norm_real (k+2:ℝ)]
  rw [div_le_iff₀ (by positivity : 0 < (k+2:ℝ))]
  have hh : ‖repeatAt (B m m) k z‖ ≤ 11/9 * 0.26^k :=
    tsum_of_norm_bounded (geometric k) (fun j => term_le (finite_majorant m) k j z p)
  exact hh.trans (by nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 0.26^k) (Nat.cast_nonneg (α := ℝ) k)])

theorem U_analytic (m : ℕ) : DifferentiableOn ℂ (U m) smallDisc :=
  Complex.differentiableOn_tsum_of_summable_norm
    (F := fun k z => repeatAt (B m m) k z / (k+2:ℂ)) cycleGeom.summable
    (fun k => (repeat_analytic (finite_majorant m) k).div_const _) discOpen (cycleTerm_le m)

theorem U_le (m : ℕ) {z : ℂ} (p : z ∈ smallDisc) : ‖U m z‖ ≤ 1 :=
  (tsum_of_norm_bounded cycleGeom (fun k => cycleTerm_le m k z p)).trans (by norm_num)

@[simp] theorem repeat_conj (b : ℕ → ℕ) (k : ℕ) (z : ℂ) :
    repeatAt b k (conj z) = conj (repeatAt b k z) := by
  simp [repeatAt, Complex.conj_tsum,sectorTerm]

@[simp] theorem U_conj (m : ℕ) (z : ℂ) : U m (conj z) = conj (U m z) := by
  simp [U,Complex.conj_tsum,show conj (2:ℂ) = 2 by simp [← one_add_one_eq_two]]

theorem U_real (m : ℕ) (x : ℝ) : U m x = (cycleSum (B m m) x : ℂ) := by
  simp [U,repeatAt,sectorTerm,cycleSum,repetition,Complex.ofReal_tsum]

end KimPark.Sharp
