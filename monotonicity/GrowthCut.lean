import GrowthBase
import Conjectures.KPRadii
import Conjectures.KPCriticalLower
import Conjectures.KPAngles

/-! Simultaneous traces on the same analytic branch, for T and C z F - T.
We need the size of both jumps and a two-sided contour error. -/
noncomputable section
namespace KimPark.Increment
open Real MeasureTheory Set KimPark.Sharp
set_option maxHeartbeats 1400000

def reflectSign {a : ℕ → ℝ} {J : ℝ → ℝ} (s : Continuation a J) :
    Continuation (fun n => -a n) (fun x => -J x) where
  G w := -s.G w
  continuous := s.continuous.neg
  analytic := s.analytic.neg
  series := by
    intro θ h
    simpa only [Complex.ofReal_neg,neg_mul] using (s.series θ h).neg
  bounded := by intro θ h; rw [norm_neg]; exact s.bounded θ h
  lips := by
    intro x h
    rw [neg_sub_neg,← neg_sub,s.lips x h,Complex.ofReal_neg,neg_mul]

theorem two_sided {a : ℕ → ℝ} {J : ℝ → ℝ} (s : Continuation a J) (n : ℕ) :
    |a n - area (density J n)/π| ≤ 3/1.018^n := by
  have t := deform (s.weighted n) s.regular
  have v := deform ((reflectSign s).weighted n) (reflectSign s).regular
  have eq : density (fun x => -J x) n = fun x => -density J n x := by
    funext x; simp only [density,neg_div]
  rw [eq,intervalIntegral.integral_neg,neg_div] at v
  unfold area
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The same inequalities hold for the two jumps and for their densities.
Here x is the cut coordinate u, and w is the common weight. -/
structure JumpBounds (x w f g : ℝ) : Prop where
  lo : 0.686*w ≤ f
  hi : f ≤ 0.763*w
  low : 0.69*x*f ≤ g
  high : g ≤ 0.86*x*f

lemma JumpBounds.div {x w f g D : ℝ} (h : JumpBounds x w f g) (p : 0 ≤ D) :
    JumpBounds x (w/D) (f/D) (g/D) := by
  constructor <;> rw [← mul_div_assoc] <;> apply div_le_div_of_nonneg_right _ p
  · exact h.lo
  · exact h.hi
  · exact h.low
  · exact h.high

abbrev FineJump (δ b J : ℝ) := JumpBounds (u δ) (√δ) b J

end KimPark.Increment
