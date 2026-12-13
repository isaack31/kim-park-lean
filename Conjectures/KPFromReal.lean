import Conjectures.KPRealRows
import Conjectures.KPRealCircle

/-! Interface to the real part of the proof. Only the values of the
generating functions on positive real arguments enter these hypotheses. -/
noncomputable section
namespace KimPark.Sharp
open Real Set

structure RealData (m : ℕ) (r η : ℝ) : Prop where
  series : RealCircle m r η
  low : 0.59 ≤ η
  high : η ≤ 0.622
  coefficients : RealRows m r η

/-- An extension all the way to the closed log-annulus, with the jump
and the outer bound required by the coefficient transfer. -/
theorem continuation_of_real_data {m : ℕ} {r η C : ℝ} (d : RealData m r η)
    (p : 0 ≤ C) (q : C ≤ 2.33) :
    ∃ J : ℝ → ℝ, Nonempty (Continuation (scaled m r C) J) ∧
      ∀ δ ∈ Ioc (0:ℝ) 0.018, Nonempty (Lip (C*r*exp η) δ (J δ)) := by
  have b := bounds_of_real d.series.positive.le d.series.small d.low d.high d.coefficients
  exact b.has_continuation d.series.circle p q

end KimPark.Sharp
