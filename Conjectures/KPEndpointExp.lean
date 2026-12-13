import Conjectures.KPInterval

/-! Rational bounds for the exponentials in the two endpoint tests. -/
namespace KimPark.Sharp.Grid
open Real
set_option maxHeartbeats 2400000

lemma negLo : 0.55419567298027 ≤ exp (-0.59023745427) := by
  have b := (abs_le.mp (Real.exp_bound (x := -0.59023745427)
    (by norm_num) (n := 17) (by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  linarith

lemma negA : exp (-0.590237454281) ≤ 0.55419567297418 := by
  have b := (abs_le.mp (Real.exp_bound (x := -0.590237454281)
    (by norm_num) (n := 17) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  linarith

lemma negB : 0.55419567297306 ≤ exp (-0.590237454283) := by
  have b := (abs_le.mp (Real.exp_bound (x := -0.590237454283)
    (by norm_num) (n := 17) (by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  linarith

lemma negHi : exp (-0.59023745430) ≤ 0.55419567296365 := by
  have b := (abs_le.mp (Real.exp_bound (x := -0.59023745430)
    (by norm_num) (n := 17) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  linarith

lemma posA : exp 0.590237454281 ≤ 1.80441683103252 := by
  have b := (abs_le.mp (Real.exp_bound (x := 0.590237454281)
    (by norm_num) (n := 17) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  linarith

lemma posB : 1.80441683103612 ≤ exp 0.590237454283 := by
  have b := (abs_le.mp (Real.exp_bound (x := 0.590237454283)
    (by norm_num) (n := 17) (by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  linarith

lemma expA : exp 0.84237042531167 ≤ 2.3218642645751 := by
  have b := (abs_le.mp (Real.exp_bound (x := 0.84237042531167)
    (by norm_num) (n := 17) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  linarith

lemma expB : 2.3218642645921 ≤ exp 0.84237042531911 := by
  have b := (abs_le.mp (Real.exp_bound (x := 0.84237042531911)
    (by norm_num) (n := 17) (by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  linarith

end KimPark.Sharp.Grid
