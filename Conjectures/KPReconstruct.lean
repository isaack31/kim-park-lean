import Conjectures.KPRadial

/-! Reconstruction of the contour data from radial estimates. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
set_option maxHeartbeats 1500000

/-- Raw derivative and cosine estimates on the upper side of the real slit.
A is C times the critical radius times the critical forest value. -/
structure Lip (A δ J : ℝ) where
  b : ℝ
  h : ℝ
  D₂ : ℝ
  L : ℝ
  positive : 0 < b
  derivative : 2.2*h ≤ 1.11*δ
  dlo : 2.2 ≤ D₂
  dhi : D₂ ≤ 3
  lo : 0.55*δ - 1.11*δ*h ≤ L
  up : L ≤ 0.77*δ
  coslo : 0.96*b^2*D₂/2 ≤ L
  coshi : L ≤ b^2*D₂/2
  value : J = A*(1+δ)*exp (-h)*sin b - b

namespace Bounds
variable {m : ℕ} {r η : ℝ} (b : Bounds m r η)
include b

def lip (b : Bounds m r η) (C : ℝ) (g : Branch (Phi m r) η)
    {δ : ℝ} (h : δ ∈ Ioc (0:ℝ) 0.018) :
    Lip (C*r*exp η) δ (traceJump m r C g.Y δ) := by
  let x := log (1+δ)
  let w := (x : ℂ)
  let y := g.Y w
  have p := h.1
  have q := h.2
  have hx : x ∈ Icc 0 width :=
    ⟨log_nonneg (by linarith),log_le_log (by linarith) (by linarith)⟩
  have hw : w ∈ upper := positive_band hx
  have ax : w.im = 0 := rfl
  have eq : excess w.re = δ := by
    change exp (log (1+δ))-1 = δ
    rw [exp_log (by linarith : 0 < 1+δ)]
    ring
  have f : Phi m r w y = y := g.fixed w (upper_band hw)
  have hy : y ∈ window η := g.inside w hw
  have a := hy.2.1
  have j : 0 < y.im := by
    rcases hy.2.2.eq_or_lt with e|e
    · have h0 := (b.real_fixed hw ax a e.symm f).2
      linarith
    · exact e
  let row := b.rows w hw y.re a
  let t := Classical.choose row
  have d : Radial t.toWeights y.re η δ := eq ▸ Classical.choose_spec row
  have h1 := t.axisSlope (y := y) rfl ax j.le
  rw [f] at h1
  have hk : 1 ≤ t.d₁ := le_of_mul_le_mul_right (by rwa [one_mul]) j
  -- Keep b and h definitionally equal to the branch coordinates.
  -- Both jump estimates can then use this same reconstruction.
  have steep := d.steep hk
  have dh := steep.1
  have dlo := steep.2.1
  have cap : y.im^2 ≤ 0.03 := by
    have m1 := t.size (y := y) rfl
    rw [f] at m1
    have m2 : ‖y‖ ≤ η+0.014 := by linarith [d.size]
    have m3 : η-0.01 ≤ y.re := by linarith
    linarith only [b.high,im_sq_bound (by linarith [b.low]) m3 m2]
  have deficit := t.axisDeficit (y := y) rfl ax j.le
  rw [f] at deficit
  have e4 := (d.near (by linarith)).2.2.2.1
  have z : 0.96*t.d₂/2 ≤ t.d₂/2-t.d₄*y.im^2/24 := by
    linarith only [dlo,mul_le_mul_of_nonneg_right e4 (sq_nonneg y.im),
      mul_le_mul_of_nonneg_right cap (show 0 ≤ t.d₂ by linarith)]
  refine ⟨y.im,η-y.re,t.d₂,t.M-y.re,j,dh,dlo,steep.2.2.1,steep.2.2.2.1,
    steep.2.2.2.2,?_,?_,traceJump_eq m r C η g.Y p.le⟩
  · linarith only [deficit.1,mul_le_mul_of_nonneg_left z (sq_nonneg y.im)]
  · linarith only [deficit.2]

/-- Neither a continued function nor any of its boundary values is supplied. -/
theorem has_continuation (c : Circle m r η) {C : ℝ} (p : 0 ≤ C) (q : C ≤ 2.33) :
    ∃ J : ℝ → ℝ, Nonempty (Continuation (scaled m r C) J) ∧
      ∀ δ ∈ Ioc (0:ℝ) 0.018, Nonempty (Lip (C*r*exp η) δ (J δ)) := by
  let g := c.branch (b.strip c) b.inner
  exact ⟨_,⟨c.continuation p q (b.strip c) b.inner g⟩,fun _ h => ⟨b.lip C g h⟩⟩

end Bounds
end KimPark.Sharp
