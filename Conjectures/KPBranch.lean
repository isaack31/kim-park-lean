import Conjectures.KPHalfStrip
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Reflection across the negative ray. At angle π the two halves agree
by contraction. Differentiability there follows directly by local inversion. -/
noncomputable section
namespace KimPark.Sharp
open Real Set Topology Filter
open scoped ComplexConjugate
open Complex (I)
set_option maxHeartbeats 1000000

structure Branch (φ : ℂ → ℂ → ℂ) (η : ℝ) where
  Y : ℂ → ℂ
  continuous : ContinuousOn Y band
  analytic : DifferentiableOn ℂ Y core
  fixed : ∀ w ∈ band, φ w (Y w) = Y w
  inside : ∀ w ∈ upper, Y w ∈ window η
  symmetry : ∀ w ∈ band, Y (across w) = conj (Y w)

namespace StripMap
variable {φ : ℂ → ℂ → ℂ} {η : ℝ} (s : StripMap φ η)
include s

lemma reflect_simple {w a : ℂ} (hw : w ∈ band) (d : deriv (φ w) a ≠ 1) :
    deriv (φ (across w)) (conj a) ≠ 1 := by
  have D : DifferentiableAt ℂ (φ w) a :=
    (s.analytic w hw a).differentiableAt.comp _ ((differentiableAt_const w).prodMk differentiableAt_id)
  have he : φ (across w) = conj ∘ φ w ∘ conj := by
    funext y
    simpa using s.reflect w hw (conj y)
  rw [he,D.hasDerivAt.conj_conj.deriv]
  intro e
  apply d
  simpa using congrArg (starRingEnd ℂ) e

def lift (s : StripMap φ η) (seed : ∃ w ∈ upper, 0 < w.im ∧ w.im < π ∧ ∃ y ∈ window η, φ w y = y) :
    Branch φ η := by
  classical
  choose! g hg using s.propagates seed
  have hcont : ContinuousOn g upper := rootContinuous compactUpper (compactWindow η)
    (φ := φ) (by
      rintro ⟨w,y⟩ ⟨hw,_⟩
      exact (s.analytic w (upper_band hw) y).continuousAt.continuousWithinAt)
    hg (fun w hw a ha e => s.unique hw (hg w hw).1 ha (hg w hw).2 e)
  let Y (w : ℂ) := if w.im ≤ π then g w else conj (g (across w))
  have top (w : ℂ) (h : w ∈ upper) : Y w = g w := if_pos h.2.2
  have bot (w : ℂ) (h : across w ∈ upper) : Y w = conj (g (across w)) := by
    unfold Y
    split
    · rename_i hle
      have ax : w.im = π := by
        have := h.2.2
        rw [across_im] at this
        linarith
      rw [across_axis ax] at h ⊢
      exact (s.real_axis h ax (hg w h).1 (hg w h).2).symm
    · rfl
  have casesB {w : ℂ} (h : w ∈ band) : w ∈ upper ∨ across w ∈ upper := by
    rcases le_total w.im π with a|a
    · exact .inl ⟨h.1,h.2.1,a⟩
    · exact .inr (across_upper h a)
  have symm (w : ℂ) (h : w ∈ band) : Y (across w) = conj (Y w) := by
    rcases casesB h with a|a
    · rw [bot _ (by simpa using a : across (across w) ∈ upper),twice,top w a]
    · rw [top _ a,bot w a,starRingEnd_self_apply]
  have cont : ContinuousOn Y band := by
    have hc : Continuous across := by unfold across; fun_prop
    have h₁ : ContinuousOn Y upper := hcont.congr top
    have h₂ : ContinuousOn Y (across ⁻¹' upper) :=
      (hcont.comp hc.continuousOn (mapsTo_preimage _ _)).star.congr bot
    have closed := compactUpper.isClosed
    exact (h₁.union_of_isClosed h₂ closed (closed.preimage hc)).mono (fun _ hw => casesB hw)
  have fx (w : ℂ) (h : w ∈ band) : φ w (Y w) = Y w := by
    rcases casesB h with a|a
    · rw [top _ a]; exact (hg _ a).2
    · have eq := s.reflect _ (upper_band a) (g (across w))
      rwa [twice,(hg _ a).2,← bot w a] at eq
  refine ⟨Y,cont,?_,fx,fun w h => by rw [top w h]; exact (hg w h).1,symm⟩
  intro w h
  have hw : w ∈ interior band := by
    rw [band,Complex.interior_reProdIm,interior_Icc,interior_Icc]
    exact h
  have simple (v : ℂ) (hv : v ∈ upper) (p : 0 < v.im) : deriv (φ v) (Y v) ≠ 1 := by
    obtain ⟨a,b⟩ := hg v hv
    rw [top _ hv]
    exact (s.sector v hv).simple a.2.1 a.2.2 b (by linarith [a.2.2])
  apply DifferentiableAt.differentiableWithinAt
  refine rootDifferentiable cont fx hw (s.analytic w (interior_subset hw) _) ?_
  rcases casesB (interior_subset hw) with a|a
  · exact simple w a h.2.1
  · have d := s.reflect_simple (upper_band a) (simple _ a (by rw [across_im]; linarith [h.2.2]))
    rwa [← symm _ (upper_band a),twice] at d

end StripMap
end KimPark.Sharp
