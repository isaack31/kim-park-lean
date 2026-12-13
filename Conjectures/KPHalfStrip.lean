import Conjectures.KPIsolation
import Conjectures.KPCompactRoot

/-! Continuation over the upper half of the log-annulus. The real
endpoints are included, even at the characteristic double root. -/
noncomputable section
namespace KimPark.Sharp
open Real Set Topology
open scoped ComplexConjugate
open Complex (I)
set_option maxHeartbeats 1000000

def upper := Complex.reProdIm (Icc 0 width) (Icc 0 π)
def band := Complex.reProdIm (Icc 0 width) (Icc 0 (2*π))
def core := Complex.reProdIm (Ioo 0 width) (Ioo 0 (2*π))
def across (z : ℂ) : ℂ := conj z + ↑(2*π:ℝ)*I
def window (η : ℝ) := {y : ℂ | ‖y‖ ≤ 0.65 ∧ y.re ≤ η ∧ 0 ≤ y.im}

@[simp] lemma across_re (w : ℂ) : (across w).re = w.re := by simp [across]
@[simp] lemma across_im (w : ℂ) : (across w).im = 2*π - w.im := by simp [across]; ring
@[simp] lemma twice (w : ℂ) : across (across w) = w := by apply Complex.ext <;> simp
lemma upper_band : upper ⊆ band := fun _ h => ⟨h.1,h.2.1,by linarith [h.2.2,pi_pos]⟩
lemma band_across {w : ℂ} (h : w ∈ band) : across w ∈ band :=
  ⟨by simpa using h.1,by simp; constructor <;> linarith [h.2.1,h.2.2]⟩
lemma across_upper {w : ℂ} (h : w ∈ band) (u : π ≤ w.im) : across w ∈ upper :=
  ⟨by simpa using h.1,by simp; constructor <;> linarith [h.2.2]⟩
lemma across_axis {w : ℂ} (h : w.im = π) : across w = w := by
  apply Complex.ext <;> simp [h]
  ring

lemma compactUpper : IsCompact upper := by
  exact (Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_Icc.reProdIm isClosed_Icc, isCompact_Icc.isBounded.reProdIm isCompact_Icc.isBounded⟩)

lemma compactWindow (η : ℝ) : IsCompact (window η) := by
  have K : IsCompact {y : ℂ | ‖y‖ ≤ 0.65} := by
    simpa [Metric.closedBall,dist_eq_norm] using isCompact_closedBall (0:ℂ) 0.65
  exact K.inter_right ((isClosed_le Complex.continuous_re continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_im))

/-- Conditions solely on the implicit map. The input w represents z=r exp(w).
The conditions on the right and bottom edges only concern the open angles. -/
structure StripMap (φ : ℂ → ℂ → ℂ) (η : ℝ) : Prop where
  analytic : ∀ w ∈ band, ∀ y, AnalyticAt ℂ (Function.uncurry φ) (w,y)
  reflect : ∀ w ∈ band, ∀ y, φ (across w) (conj y) = conj (φ w y)
  sector : ∀ w ∈ upper, Sector (φ w) η w.im
  bottom : ∀ w ∈ upper, 0 < w.im → w.im < π → ∀ y ∈ window η, y.im = 0 → 0 < (φ w y).im
  right : ∀ w ∈ upper, 0 < w.im → w.im < π → ∀ y ∈ window η, y.re = η →
    0 < y.im → ‖y‖ ≤ η+0.014 → (φ w y).re = η → y.im < (φ w y).im

namespace StripMap
variable {φ : ℂ → ℂ → ℂ} {η : ℝ} (s : StripMap φ η)
include s

lemma unique {w a b : ℂ} (hw : w ∈ upper) (ha : a ∈ window η) (hb : b ∈ window η)
    (ea : φ w a = a) (eb : φ w b = b) : a = b :=
  (s.sector w hw).unique ha.2.1 hb.2.1 ha.2.2 hb.2.2 ea eb

lemma propagates (seed : ∃ w ∈ upper, 0 < w.im ∧ w.im < π ∧ ∃ y ∈ window η, φ w y = y) :
    ∀ w ∈ upper, ∃ y ∈ window η, φ w y = y := by
  let T := Complex.reProdIm (Icc 0 width) (Ioo 0 π)
  have conn : Convex ℝ T :=
    ((convex_Icc (0:ℝ) width).linear_preimage Complex.reLm).inter
      ((convex_Ioo (0:ℝ) π).linear_preimage Complex.imLm)
  have cl : closure T = upper := by
    unfold T upper
    rw [Complex.closure_reProdIm, isClosed_Icc.closure_eq, closure_Ioo pi_pos.ne]
  obtain ⟨v,hv,pv,qv,y,hy,ey⟩ := seed
  refine rootPropagation compactUpper (compactWindow η) conn.isPreconnected cl
    (fun w h z _ => s.analytic w (upper_band h) z) ⟨v,⟨hv.1,pv,qv⟩,y,hy,ey⟩ ?_
  rintro w ⟨hw,p,q⟩ a ha e
  have h : w ∈ upper := ⟨hw,p.le,q.le⟩
  have sec := s.sector w h
  have b : 0 < a.im := by
    by_contra! n
    have := s.bottom w h p q a ha (le_antisymm n ha.2.2)
    rw [e] at this
    linarith
  have r : a.re < η := by
    by_contra! n
    have k := ha.2.1.antisymm n
    have := s.right w h p q a ha k b (by simpa [e] using sec.size a ha.2.1) (by rw [e,k])
    simp [e] at this
  have m : ‖a‖ < 0.65 := by
    have h1 := sec.size a ha.2.1
    rw [e] at h1
    linarith [sec.high]
  refine ⟨?_,sec.simple ha.2.1 ha.2.2 e (by linarith)⟩
  exact mem_interior_iff_mem_nhds.mpr (Filter.inter_mem
    (continuous_norm.continuousAt.eventually (ge_mem_nhds m))
    (Filter.inter_mem (Complex.continuous_re.continuousAt.eventually (ge_mem_nhds r))
      (Complex.continuous_im.continuousAt.eventually (le_mem_nhds b))))

lemma real_axis {w y : ℂ} (hw : w ∈ upper) (ax : w.im = π) (hy : y ∈ window η)
    (e : φ w y = y) : conj y = y := by
  have sec := s.sector w hw
  have a : y.re ≤ η-0.021 := by
    by_contra! h
    linarith [sec.narrow h.le hy.2.1 hy.2.2 e, pi_gt_three]
  have h := s.reflect w (upper_band hw) y
  rw [across_axis ax,e] at h
  have q := sec.contract (d := 0.021) (a := conj y) (by norm_num) a a
  rw [h,e] at q
  by_contra n
  linarith [norm_pos_iff.mpr (sub_ne_zero.mpr n)]

end StripMap
end KimPark.Sharp
