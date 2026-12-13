import Finite
import Conjectures.KPRadii
import Conjectures.KPTrueRadius
import Conjectures.KPFiniteTests
import Lean.Util.CollectAxioms

/-! The lower estimate is unconditional. The reduction of the upper
estimate ends with inequalities at the corners of explicit boxes. -/
noncomputable section
namespace KimPark.Sharp
open MeasureTheory Real Set Filter Topology

theorem finiteWindow :
    (∀ m n, 3 ≤ m → 1 ≤ n → n ≤ 1451 → (ratio m n : ℝ) < 2.321) ∧
    ∃ x ∈ ratios, 2.3199 < x := by
  constructor
  · intro m n hm hn hi
    have e := (Rat.cast_lt (K := ℝ)).mpr (finiteUpper m n hm hn hi)
    push_cast at e
    linarith
  · refine ⟨_,⟨1450,1451,by decide,by decide,rfl⟩,?_⟩
    have e := (Rat.cast_lt (K := ℝ)).mpr witnessLower
    push_cast at e
    linarith

/-- An unconditional enclosure of the supremum over *all* orders. -/
theorem global_bracket : 2.3199 < sSup ratios ∧ sSup ratios ≤ 2.834 := by
  exact ⟨by linarith [supremum_bounds.1],supremum_bounds.2⟩

/-- Explicit remaining analytic inputs for the upper estimate. -/
structure Slit (ρ ξ : ℝ) (m : ℕ) where
  r : ℝ
  η : ℝ
  J : ℝ → ℝ
  radius : ρ ≤ r
  smallRadius : r ≤ 0.25
  critical : η - exp (-η) ≥ cycleSum (B m m) r + r^(m+1)
  boundary : ∀ δ ∈ Ioc (0:ℝ) 0.018, Lip (1/(ρ*exp ξ)*r*exp η) δ (J δ)
  extension : Continuation (scaled m r (1/(ρ*exp ξ))) J

theorem strict_of_slits {ρ ξ : ℝ} (box : Bracket ρ ξ) (u : UnrestrictedPoint ρ ξ)
    (models : ∀ m : ℕ, 3 ≤ m → Slit ρ ξ m) :
    ∀ x ∈ ratios, x < 1/(ρ*exp ξ) := by
  have pr : 0 < ρ := by linarith [box.left]
  have hc : 2.321 ≤ 1/(ρ*exp ξ) := by linarith [box.interval.1]
  rintro _ ⟨m,n,hm,hn,rfl⟩
  by_cases hi : n ≤ 1451
  · exact (finiteWindow.1 m n hm hn hi).trans_le hc
  obtain _|j := n
  · omega
  have hn' : 1450 ≤ j+1 := by omega
  let s := models m hm
  have loss := cycle_loss pr (by linarith [box.right]) s.radius
    (exp_le_one_iff.mpr (by linarith [box.lo])) u.trees
    (cycles (finite_le_diag m) (pr.trans_le s.radius).le s.smallRadius)
    (cycles (b := groups) (fun _ => le_rfl) pr.le (by linarith [box.right]))
  have a := critical_factor pr s.radius (critical_order s.critical u.critical.symm loss).le
  have contour := deform (s.extension.weighted (j+1)) s.extension.regular
  rw [scaled, if_neg (by omega)] at contour
  have h := transfer hn' (pr.trans_le s.radius) (J := s.J) (by
    intro δ hδ
    let l := s.boundary δ hδ
    have hb := lip_bounds hδ.1 hδ.2 l.positive l.derivative l.dlo l.dhi l.lo l.up l.coslo l.coshi
    rw [l.value]
    exact (jump hδ.1 hδ.2 l.positive a hb.1 hb.2.1 hb.2.2).le)
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 0.018)]
      exact contDensity _ s.extension.regular)) contour
  rw [realRatio, div_lt_iff₀ (posF _ _ hm)]
  exact sub_pos.mp h

theorem sharp_of_analytic_data {ρ ξ : ℝ} (box : Bracket ρ ξ) (u : UnrestrictedPoint ρ ξ)
    (models : ∀ m : ℕ, 3 ≤ m → Slit ρ ξ m) :
    IsLUB ratios (1/(ρ*exp ξ)) ∧ (∀ x ∈ ratios, x < 1/(ρ*exp ξ)) ∧
    2.3218642644 < 1/(ρ*exp ξ) ∧ 1/(ρ*exp ξ) < 2.3218642648 := by
  have pr : 0 < ρ := by linarith [box.left]
  have upper := strict_of_slits box u models
  exact ⟨⟨fun _ h => (upper _ h).le, fun _ h => least_of_point pr u h⟩, upper, box.interval⟩

/-- The order of the radii, the singleton correction, and the contour
data follow from the real estimates. -/
def RealData.slit {ρ ξ r η : ℝ} {m : ℕ} (d : RealData m r η) (hm : 3 ≤ m)
    (box : Bracket ρ ξ) (u : UnrestrictedPoint ρ ξ) : Slit ρ ξ m := by
  let C := 1/(ρ*exp ξ)
  have ex := continuation_of_real_data (C := C) d
    (by unfold C; linarith [box.interval.1]) (by unfold C; linarith [box.interval.2])
  let J := Classical.choose ex
  have h := Classical.choose_spec ex
  have ord := d.radius_gt (by omega) (by linarith [box.right]) u.trees u.critical
  exact ⟨r,η,J,ord.le,d.series.small,d.correction (by omega),
    fun δ hδ => Classical.choice (h.2 δ hδ),Classical.choice h.1⟩

theorem sharp_of_real_data {ρ ξ : ℝ} (box : Bracket ρ ξ) (u : UnrestrictedPoint ρ ξ)
    (models : ∀ m : ℕ, 3 ≤ m → ∃ r η : ℝ, RealData m r η) :
    IsLUB ratios (1/(ρ*exp ξ)) ∧ (∀ x ∈ ratios, x < 1/(ρ*exp ξ)) ∧
    2.3218642644 < 1/(ρ*exp ξ) ∧ 1/(ρ*exp ξ) < 2.3218642648 := by
  choose! r η hd using models
  exact sharp_of_analytic_data box u (fun m h => (hd m h).slit h box u)

/-- Only the finite-palette real coefficient estimates remain.
The unrestricted point and its enclosure are constructed in the library. -/
theorem sharp_of_moments
    (models : ∀ m : ℕ, 3 ≤ m → ∃ r η : ℝ, MomentData m r η) :
    ∃ ρ ξ : ℝ, Bracket ρ ξ ∧ UnrestrictedPoint ρ ξ ∧
      IsLUB ratios (1/(ρ*exp ξ)) ∧ (∀ x ∈ ratios, x < 1/(ρ*exp ξ)) ∧
      2.3218642644 < 1/(ρ*exp ξ) ∧ 1/(ρ*exp ξ) < 2.3218642648 := by
  obtain ⟨ρ,ξ,b,u,_⟩ := critical_lower
  refine ⟨ρ,ξ,b,u,sharp_of_real_data b u ?_⟩
  intro m hm
  obtain ⟨r,η,d⟩ := models m hm
  exact ⟨r,η,d.realData⟩

/-- A single expansion per finite palette, with moment tests at two radii.
The forest radius in the conclusion is the actual convergence threshold. -/
theorem sharp_of_corners
    (models : ∀ m : ℕ, 3 ≤ m → ∃ r η : ℝ, CornerData m r η) :
    ∃ ρ ξ : ℝ, Bracket ρ ξ ∧ UnrestrictedPoint ρ ξ ∧
      HasSum (row forest ρ) (exp ξ) ∧
      (∀ x : ℝ, 0 ≤ x → (Summable (row forest x) ↔ x ≤ ρ)) ∧
      IsLUB ratios (1/(ρ*exp ξ)) ∧ (∀ x ∈ ratios, x < 1/(ρ*exp ξ)) ∧
      2.3218642644 < 1/(ρ*exp ξ) ∧ 1/(ρ*exp ξ) < 2.3218642648 := by
  obtain ⟨ρ,ξ,b,u,f,radius,_⟩ := lower_at_radius
  refine ⟨ρ,ξ,b,u,f,radius,sharp_of_real_data b u ?_⟩
  intro m hm
  obtain ⟨r,η,d⟩ := models m hm
  exact ⟨r,η,d.moments.realData⟩

/-- The counting series supply the positive expansions. The remaining
input is the existence of parameters satisfying the two-radius tests. -/
theorem sharp_of_corner_tests
    (models : ∀ m : ℕ, 3 ≤ m → ∃ r η : ℝ, CornerTests m r η) :
    ∃ ρ ξ : ℝ, Bracket ρ ξ ∧ UnrestrictedPoint ρ ξ ∧
      HasSum (row forest ρ) (exp ξ) ∧
      (∀ x : ℝ, 0 ≤ x → (Summable (row forest x) ↔ x ≤ ρ)) ∧
      IsLUB ratios (1/(ρ*exp ξ)) ∧ (∀ x ∈ ratios, x < 1/(ρ*exp ξ)) ∧
      2.3218642644 < 1/(ρ*exp ξ) ∧ 1/(ρ*exp ξ) < 2.3218642648 := by
  apply sharp_of_corners
  intro m hm
  obtain ⟨r,η,d⟩ := models m hm
  exact ⟨r,η,d.data⟩

/-- A finite list of endpoint inequalities per palette suffices. -/
theorem sharp_of_finite_tests
    (models : ∀ m : ℕ, 3 ≤ m → ∃ a b c d : ℝ, FiniteTests m a b c d) :
    ∃ ρ ξ : ℝ, Bracket ρ ξ ∧ UnrestrictedPoint ρ ξ ∧
      HasSum (row forest ρ) (exp ξ) ∧
      (∀ x : ℝ, 0 ≤ x → (Summable (row forest x) ↔ x ≤ ρ)) ∧
      IsLUB ratios (1/(ρ*exp ξ)) ∧ (∀ x ∈ ratios, x < 1/(ρ*exp ξ)) ∧
      2.3218642644 < 1/(ρ*exp ξ) ∧ 1/(ρ*exp ξ) < 2.3218642648 := by
  apply sharp_of_corner_tests
  intro m hm
  obtain ⟨a,b,c,d,h⟩ := models m hm
  exact h.box.corner_tests

end KimPark.Sharp

open Lean in
run_cmd do
  for name in [``KimPark.Sharp.stable, ``KimPark.Sharp.groups_eq,
               ``KimPark.Sharp.majorant, ``KimPark.Sharp.cycles,
               ``KimPark.Sharp.forest_eq, ``KimPark.Sharp.finiteWindow,
               ``KimPark.Sharp.global_bracket, ``KimPark.Sharp.moments, ``KimPark.Sharp.wall_excess,
               ``KimPark.Sharp.jump, ``KimPark.Sharp.transfer,
               ``KimPark.Sharp.deform, ``KimPark.Sharp.cycle_loss,
               ``KimPark.Sharp.series_lower, ``KimPark.Sharp.sharp_of_analytic_data,
               ``KimPark.Sharp.continuation_of_real_data, ``KimPark.Sharp.sharp_of_real_data,
               ``KimPark.Sharp.supremum_bounds, ``KimPark.Sharp.sharp_of_moments,
               ``KimPark.Sharp.sharp_of_corners, ``KimPark.Sharp.sharp_of_corner_tests,
               ``KimPark.Sharp.sharp_of_finite_tests] do
    let used ← collectAxioms name
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"{name} : {used}"

#print axioms KimPark.Sharp.sharp_of_finite_tests
