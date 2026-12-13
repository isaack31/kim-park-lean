import Conjectures.KPCircle

/-! Reconstruction of G = C z F - T and of its actual jump. The input
contains no solution away from the circle, Fourier trace or contour bound. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
open scoped ComplexConjugate
open Complex (I)
set_option maxHeartbeats 1300000

def scaled (m : ℕ) (r C : ℝ) (n : ℕ) :=
  if n = 0 then 0 else r^n * (C * F m (n-1) - B m m (n-1))

def observable (m : ℕ) (r C : ℝ) (Y : ℂ → ℂ) (w : ℂ) : ℂ :=
  C * point r w * Complex.exp (Y w) - (Y w - U m (point r w))

def traceJump (m : ℕ) (r C : ℝ) (Y : ℂ → ℂ) (δ : ℝ) : ℝ :=
  (observable m r C Y (log (1+δ))).im

lemma point_real (r x : ℝ) : point r x = ↑(r * exp x) := by
  simp [point,Complex.ofReal_exp]

lemma traceJump_eq (m : ℕ) (r C η : ℝ) (Y : ℂ → ℂ) {δ : ℝ} (hd : 0 ≤ δ) :
    let a := Y (log (1+δ))
    traceJump m r C Y δ = C*r*exp η*(1+δ)*exp (-(η-a.re))*sin a.im - a.im := by
  dsimp only [traceJump,observable]
  rw [point_real,exp_log (by linarith : 0 < 1+δ),U_real]
  simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.mul_re,
    Complex.exp_im,zero_mul,mul_zero,add_zero,sub_zero]
  rw [show -(η-(Y ↑(log (1+δ))).re) = (Y ↑(log (1+δ))).re-η by ring,
      exp_sub]
  field_simp

lemma core_band : core ⊆ band := fun _ h => ⟨⟨h.1.1.le,h.1.2.le⟩,h.2.1.le,h.2.2.le⟩

lemma exp_small : exp 0.65 ≤ 2 := by
  have h := (abs_le.mp (Real.exp_bound (x := 0.65)
    (by norm_num) (n := 6) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

namespace Circle
variable {m : ℕ} {r η : ℝ} (c : Circle m r η)
include c

theorem coefficients {C : ℝ} (s : StripMap (Phi m r) η)
    (normD : ∀ w ∈ upper, w.re = 0 → ∀ a : ℂ, a.re ≤ η → ‖deriv (Phi m r w) a‖ ≤ 1)
    (b : Branch (Phi m r) η) (θ : ℝ) (h : θ ∈ Icc 0 (2*π)) :
    HasSum (fun k : ℕ => (scaled m r C k : ℂ)*Complex.exp (k*(θ*I)))
      (observable m r C b.Y (θ*I)) := by
  let w := (θ:ℂ)*I
  have e : w.re = 0 := by simp [w]
  obtain ⟨a,d⟩ := c.agrees s normD b (inner_band h) e
  have t := ((c.forestSum e).mul_left ((C:ℂ)*point r w)).sub (c.treeSum e)
  rw [← hasSum_nat_add_iff' 1]
  rw [Finset.sum_range_one,show scaled m r C 0 = 0 by simp [scaled],
    Complex.ofReal_zero,zero_mul,sub_zero,observable,d,a,germ,add_sub_cancel_right]
  refine t.congr_fun ?_
  intro j
  simp only [scaled,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
  push_cast
  change _ * Complex.exp (((j:ℂ)+1)*w) = _
  rw [show (j:ℂ)+1 = ↑(j+1:ℕ) by push_cast; rfl,Complex.exp_nat_mul]
  unfold point
  rw [mul_pow,mul_pow]
  ring

lemma outer {C : ℝ} (p : 0 ≤ C) (q : C ≤ 2.33)
    (b : Branch (Phi m r) η) {w : ℂ} (hw : w ∈ band) :
    ‖observable m r C b.Y w‖ ≤ 3 := by
  have ny : ‖b.Y w‖ ≤ 0.65 := by
    rcases le_total w.im π with a|a
    · exact (b.inside w ⟨hw.1,hw.2.1,a⟩).1
    · have h := (b.inside _ (across_upper hw a)).1
      rwa [b.symmetry _ hw,Complex.norm_conj] at h
  have ex := (exp_le_exp.mpr ((Complex.re_le_norm _).trans ny)).trans exp_small
  have z := point_size c.positive.le c.small hw
  have prod : ‖(C:ℂ)*point r w*Complex.exp (b.Y w)‖ ≤ 2.33*0.26*2 := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p,Complex.norm_exp]
    exact mul_le_mul (mul_le_mul q (le_of_lt z) (norm_nonneg _) (by norm_num))
      ex (exp_pos _).le (by norm_num)
  apply (norm_sub_le _ _).trans
  exact (add_le_add prod ((norm_sub_le _ _).trans (add_le_add ny (U_le m z)))).trans (by norm_num)

def continuation (c : Circle m r η) {C : ℝ} (p : 0 ≤ C) (q : C ≤ 2.33)
    (s : StripMap (Phi m r) η)
    (normD : ∀ w ∈ upper, w.re = 0 → ∀ a : ℂ, a.re ≤ η → ‖deriv (Phi m r w) a‖ ≤ 1)
    (b : Branch (Phi m r) η) :
    Continuation (scaled m r C) (traceJump m r C b.Y) where
  G := observable m r C b.Y
  continuous := by
    have d : Continuous (point r) := by unfold point; fun_prop
    have u := (U_analytic m).continuousOn.comp d.continuousOn
      (show MapsTo (point r) band smallDisc from fun _ => point_size c.positive.le c.small)
    exact ((continuousOn_const.mul d.continuousOn).mul b.continuous.cexp).sub (b.continuous.sub u)
  analytic := by
    have d : Differentiable ℂ (point r) := by unfold point; fun_prop
    have u := (U_analytic m).comp d.differentiableOn
      (show MapsTo (point r) core smallDisc from fun _ h => point_size c.positive.le c.small (core_band h))
    exact (((differentiableOn_const _).mul d.differentiableOn).mul b.analytic.cexp).sub
      (b.analytic.sub u)
  series := c.coefficients s normD b
  bounded := by
    intro θ h
    apply c.outer p q
    simpa [band,Complex.mem_reProdIm,width_pos.le] using h
  lips := by
    intro x h
    have reflG : observable m r C b.Y (x + ↑(2*π:ℝ)*I) =
        conj (observable m r C b.Y x) := by
      rw [show (x:ℂ)+↑(2*π:ℝ)*I = across x by simp [across]]
      simp [observable,b.symmetry _ (upper_band (positive_band h)),point_reflect,
        U_conj,Complex.exp_conj]
    rw [reflG,traceJump,show 1+(exp x-1) = exp x by ring,log_exp]
    apply Complex.ext <;> simp
    ring

end Circle
end KimPark.Sharp
