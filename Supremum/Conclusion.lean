import Finite
import Conjectures.KPRadii
import Conjectures.KPTrueRadius
import Conjectures.KPFiniteTests
import Lean.Util.CollectAxioms

/-! Combine the verified finite window with the contour estimate.
For each remaining ratio we need only the box for its own palette. -/
noncomputable section
namespace KimPark.Sharp
open MeasureTheory Real Set Filter Topology

theorem strict_of_finite_tests {ρ ξ : ℝ} (box : Bracket ρ ξ) (u : UnrestrictedPoint ρ ξ)
    (models : ∀ m : ℕ, 3 ≤ m → ∃ a b c d : ℝ, FiniteTests m a b c d) :
    ∀ x ∈ ratios, x < 1/(ρ*exp ξ) := by
  rintro _ ⟨m,n,hm,hn,rfl⟩
  by_cases hi : n ≤ 1451
  · have e := (Rat.cast_lt (K := ℝ)).mpr (finiteUpper m n hm hn hi)
    push_cast at e
    linarith [box.interval.1]
  obtain _|j := n
  · omega
  obtain ⟨_,_,_,_,tests⟩ := models m hm
  obtain ⟨r,η,k⟩ := tests.corners
  have d := k.moments.realData
  obtain ⟨J,⟨ext⟩,lip⟩ := continuation_of_real_data (C := 1/(ρ*exp ξ)) d
    (by linarith [box.interval.1]) (by linarith [box.interval.2])
  have pr : 0 < ρ := by linarith [box.left]
  have qr : ρ ≤ 0.25 := by linarith [box.right]
  have ord := (d.radius_gt (by omega) qr u.trees u.critical).le
  have loss := cycle_loss pr qr ord (exp_le_one_iff.mpr (by linarith [box.lo])) u.trees
    (cycles (finite_le_diag m) d.series.positive.le d.series.small)
    (cycles (b := groups) (fun _ => le_rfl) pr.le qr)
  have a := critical_factor pr ord (critical_order (d.correction (by omega)) u.critical.symm loss).le
  have contour := deform (ext.weighted (j+1)) ext.regular
  rw [scaled, if_neg (by omega)] at contour
  have hn' : 1450 ≤ j+1 := by omega
  have h := transfer hn' d.series.positive (J := J) (by
    intro δ hδ
    obtain ⟨l⟩ := lip δ hδ
    have hb := lip_bounds hδ.1 hδ.2 l.positive l.derivative l.dlo l.dhi l.lo l.up l.coslo l.coshi
    rw [l.value]
    exact (jump hδ.1 hδ.2 l.positive a hb.1 hb.2.1 hb.2.2).le)
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 0.018)]
      exact contDensity _ ext.regular)) contour
  rw [realRatio, div_lt_iff₀ (posF _ _ hm)]
  exact sub_pos.mp h

end KimPark.Sharp
