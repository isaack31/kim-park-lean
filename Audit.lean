import Conjectures
import Lean.Util.CollectAxioms

/- Check the finite certificate, the counting model and the quotient-level
   theorems. Reject any nonstandard axiom in the transitive dependencies. -/
open Lean in
run_cmd do
  for name in [
    ``KPFinite.rowsInf, ``KPFinite.rows3, ``KPFinite.rows4, ``KPFinite.rows5,
    ``KPFinite.threshold, ``KPFinite.finiteInequalities, ``KPUpper.J_le,
    ``KimPark.prefix_of_recurrences, ``KimPark.sharp_three, ``KimPark.bounds,
    ``KimPark.treeEquiv, ``KimPark.forestEquiv, ``KimPark.canonical_bounds,
    ``KimPark.conjecture_4_2, ``KimPark.threshold_optimal, ``KimPark.threshold_counts,
    ``KPLower.large64, ``KPLower.large90, ``KimPark.ratio_upper, ``KimPark.ratio_gap,
    ``KimPark.minimum_ratio, ``KimPark.Sharp.U_analytic, ``KimPark.Sharp.Phi_analytic,
    ``KimPark.Sharp.Sector.unique, ``KimPark.Sharp.StripMap.lift,
    ``KimPark.Sharp.bounds_of_real, ``KimPark.Sharp.RealCircle.circle,
    ``KimPark.Sharp.RealData.correction, ``KimPark.Sharp.RealData.radius_gt,
    ``KimPark.Sharp.continuation_of_real_data, ``KimPark.Sharp.Bounds.critical_sum,
    ``KimPark.Sharp.MomentData.realData, ``KimPark.Sharp.certified_point,
    ``KimPark.Sharp.certified_unrestricted, ``KimPark.Sharp.supremum_bounds,
    ``KimPark.Sharp.lower_at_radius, ``KimPark.Sharp.CornerData.moments,
    ``KimPark.Sharp.Cert.exists_row, ``KimPark.Sharp.Cert.outer_sample,
    ``KimPark.Sharp.Cert.AtRow.smaller, ``KimPark.Sharp.BoxTests.critical,
    ``KimPark.Sharp.FiniteTests.corners, ``KimPark.Sharp.Cert.block_tail,
    ``KimPark.Sharp.Cert.PointTests.tests, ``KimPark.Sharp.Cert.evaluate] do
    let used ← collectAxioms name
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    for ax in used do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"{name} : {used}"

#print axioms KimPark.conjecture_4_2
#print axioms KimPark.minimum_ratio
#print axioms KimPark.ratio_upper
#print axioms KimPark.ratio_gap
#print axioms KimPark.Sharp.continuation_of_real_data
#print axioms KimPark.Sharp.MomentData.realData
#print axioms KimPark.Sharp.supremum_bounds
#print axioms KimPark.Sharp.lower_at_radius
#print axioms KimPark.Sharp.CornerData.moments
#print axioms KimPark.Sharp.Cert.exists_row
#print axioms KimPark.Sharp.Cert.outer_sample
#print axioms KimPark.Sharp.BoxTests.critical
#print axioms KimPark.Sharp.FiniteTests.corners
#print axioms KimPark.Sharp.Cert.block_tail
#print axioms KimPark.Sharp.Cert.PointTests.tests
#print axioms KimPark.Sharp.Cert.evaluate
