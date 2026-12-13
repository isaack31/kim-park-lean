import Conjectures.KPInterval

/-! Evaluate the Taylor polynomial and its remainder bound in ℚ.
The same comparison certifies the unrestricted point and all finite boxes. -/
namespace KimPark.Sharp.Grid
open Real Finset

set_option maxRecDepth 8000
set_option maxHeartbeats 0

lemma negLo : 0.55419567298027 ≤ exp (-0.59023745427) := by
  simpa using exp_lo (-0.59023745427) 0.55419567298027 (by decide +kernel) (by decide +kernel)

lemma negA : exp (-0.590237454281) ≤ 0.55419567297418 := by
  simpa using exp_hi (-0.590237454281) 0.55419567297418 (by decide +kernel) (by decide +kernel)

lemma negB : 0.55419567297306 ≤ exp (-0.590237454283) := by
  simpa using exp_lo (-0.590237454283) 0.55419567297306 (by decide +kernel) (by decide +kernel)

lemma negHi : exp (-0.59023745430) ≤ 0.55419567296365 := by
  simpa using exp_hi (-0.59023745430) 0.55419567296365 (by decide +kernel) (by decide +kernel)

lemma posA : exp 0.590237454281 ≤ 1.80441683103252 := by
  simpa using exp_hi (0.590237454281) 1.80441683103252 (by decide +kernel) (by decide +kernel)

lemma posB : 1.80441683103612 ≤ exp 0.590237454283 := by
  simpa using exp_lo (0.590237454283) 1.80441683103612 (by decide +kernel) (by decide +kernel)

lemma expA : exp 0.84237042531167 ≤ 2.3218642645751 := by
  simpa using exp_hi (0.84237042531167) 2.3218642645751 (by decide +kernel) (by decide +kernel)

lemma expB : 2.3218642645921 ≤ exp 0.84237042531911 := by
  simpa using exp_lo (0.84237042531911) 2.3218642645921 (by decide +kernel) (by decide +kernel)

end KimPark.Sharp.Grid
