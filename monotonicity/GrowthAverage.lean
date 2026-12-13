import GrowthBase
import Increment

/-! A normalized integral on the slit. Working with b and J directly
keeps all integrands continuous, even at the zero of the weight. -/
noncomputable section
namespace KimPark.Increment
open Real MeasureTheory Set KimPark.Sharp
set_option maxHeartbeats 1300000

abbrev Reg (f : ℝ → ℝ) := ContinuousOn f (Icc 0 0.018)
def av (W : ℝ) (f : ℝ → ℝ) := area f / W

lemma u_cont : Reg u := by
  refine continuousOn_id.div (continuousOn_const.add continuousOn_id) ?_
  intro x hx
  change 1+x ≠ 0
  linarith [hx.1]

lemma u_range {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 0.018) : 0 ≤ u x ∧ u x ≤ 0.018 := by
  have p := hx.1
  unfold u
  exact ⟨by positivity, (div_le_iff₀ (by linarith)).mpr (by linarith [hx.2])⟩

lemma mass_pos {n : ℕ} (hn : 2200 ≤ n) : 0 < area (weight n) := by
  have p : 0 < n := by omega
  exact lt_of_lt_of_le (by positivity) (mass_lower hn)

section
variable {W : ℝ} {f g : ℝ → ℝ}

lemma av_mono (hw : 0 < W) (hf : Reg f) (hg : Reg g)
    (h : ∀ x ∈ Ioo (0:ℝ) 0.018, f x ≤ g x) : av W f ≤ av W g := by
  have p : (0:ℝ) ≤ 0.018 := by norm_num
  exact div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on_of_le_Ioo p (hf.intervalIntegrable_of_Icc p)
      (hg.intervalIntegrable_of_Icc p) h) hw.le

lemma av_nonneg (hw : 0 < W) (hf : Reg f)
    (h : ∀ x ∈ Ioo (0:ℝ) 0.018, 0 ≤ f x) : 0 ≤ av W f := by
  have t := av_mono hw (continuousOn_const (c := (0:ℝ))) hf h
  simpa [av,area] using t

lemma av_sub (W : ℝ) (hf : Reg f) (hg : Reg g) :
    av W (fun x => f x - g x) = av W f - av W g := by
  unfold av area
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc (by norm_num))
    (hg.intervalIntegrable_of_Icc (by norm_num)),sub_div]

lemma av_scale (W c : ℝ) (f : ℝ → ℝ) :
    av W (fun x => c*f x) = c*av W f := by
  unfold av area
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]

lemma av_self (h : 0 < area f) : av (area f) f = 1 := div_self h.ne'

lemma av_dominates (hw : 0 < W) (hf : Reg f) (hg : Reg g) (c : ℝ)
    (h : ∀ x ∈ Ioo (0:ℝ) 0.018, f x ≤ c*g x) : av W f ≤ c*av W g := by
  rw [← av_scale]
  exact av_mono hw hf (continuousOn_const.mul hg) h

lemma av_lower (hw : 0 < W) (hf : Reg f) (hg : Reg g) (c : ℝ)
    (h : ∀ x ∈ Ioo (0:ℝ) 0.018, c*f x ≤ g x) : c*av W f ≤ av W g := by
  rw [← av_scale]
  exact av_mono hw (continuousOn_const.mul hf) hg h

end

/-- Multiply the quadratic estimate by the weight before integration. -/
theorem weighted_minorant {w x f g : ℝ} (c : ℝ)
    (hw : 0 < w) (fl : 0.59*w ≤ f) (fh : f ≤ 0.86*w)
    (gl : 0.34*x*f ≤ g) (gh : g ≤ 1.02*x*f) :
    0.1275*(w*x^2) - (0.4012*c*(w*x) - 0.2006*c^2*w) ≤
      g*x - c*g - (0.68*c)*(f*x - c*f) := by
  have hf : 0 < f := by linarith
  have h := minorant (x := x) (p := f/w) (d := g/f) c
    ((le_div_iff₀ hw).mpr fl) ((div_le_iff₀ hw).mpr fh)
    ((le_div_iff₀ hf).mpr gl) ((div_le_iff₀ hf).mpr gh)
  have s := mul_le_mul_of_nonneg_left h hw.le
  convert s using 1
  · ring
  · field_simp

end KimPark.Increment
