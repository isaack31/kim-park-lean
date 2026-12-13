import Conjectures.KPAtRadius

/-! No assumption of convergence or of the two generating-function
equations is needed once the real coefficient bounds are known. -/
noncomputable section
namespace KimPark.Sharp
open Real
set_option maxHeartbeats 1300000

theorem real_circle_of_sum {m : ℕ} {r η : ℝ} (p : 0 < r) (q : r ≤ 0.25)
    (s : HasSum (row (F m) r) (exp η)) : RealCircle m r η := by
  have sub (u : ℝ) (hu : u < 0) : r * exp u ≤ 0.25 ∧
      Summable (row (F m) (r * exp u)) := by
    have le := mul_le_of_le_one_right p.le (exp_le_one_iff.mpr hu.le)
    refine ⟨le.trans q,Summable.of_nonneg_of_le (row_nn _ (by positivity)) ?_ s.summable⟩
    intro i
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le i) (Nat.cast_nonneg _)
  refine ⟨p,q,s,?_,?_⟩
  · intro u hu
    obtain ⟨hi,sf⟩ := sub u hu
    have pos : 0 ≤ r * exp u := by positivity
    rw [germ,point_real,germ_at_sum pos sf,← Complex.ofReal_exp]
    have e : valAt (F m) (r * exp u) = exp (logForest m (r * exp u)) :=
      multiset_value pos hi sf
    rw [← e]
    simp [valAt,row,forestsAt,Complex.ofReal_tsum]
  · intro u hu
    obtain ⟨hi,sf⟩ := sub u hu
    have pos : 0 ≤ r * exp u := by positivity
    rw [Phi,germ,point_real,germ_at_sum pos sf]
    exact fixed_at_sum pos hi sf

structure MomentData (m : ℕ) (r η : ℝ) : Prop where
  positive : 0 < r
  small : r ≤ 0.25
  low : 0.59 ≤ η
  high : η ≤ 0.622
  coefficients : RealRows m r η

theorem MomentData.realData {m : ℕ} {r η : ℝ} (d : MomentData m r η) :
    RealData m r η := by
  have b := bounds_of_real d.positive.le d.small d.low d.high d.coefficients
  exact ⟨real_circle_of_sum d.positive d.small (b.critical_sum d.positive.le d.small),
    d.low,d.high,d.coefficients⟩

end KimPark.Sharp
