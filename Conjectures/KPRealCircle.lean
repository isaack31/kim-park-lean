import Conjectures.KPIdentity
import Conjectures.KPCircle

/-! No boundary identity is required. The two functional equations on
the positive real interval (0,r) extend continuously to the entire circle. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
set_option maxHeartbeats 1300000

structure RealCircle (m : ℕ) (r η : ℝ) : Prop where
  positive : 0 < r
  small : r ≤ 0.25
  forests : HasSum (fun j : ℕ => (F m j:ℝ)*r^j) (exp η)
  multiset : ∀ x : ℝ, x < 0 → Complex.exp (germ m r x) = forestsAt m (point r x)
  fixed : ∀ x : ℝ, x < 0 → Phi m r x (germ m r x) = germ m r x

namespace RealCircle
variable {m : ℕ} {r η : ℝ} (c : RealCircle m r η)
include c

lemma point_le {w : ℂ} (h : w ∈ westCl) : ‖point r w‖ ≤ r := by
  rw [point,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos c.positive,Complex.norm_exp]
  exact mul_le_of_le_one_right c.positive.le (exp_le_one_iff.mpr h)

lemma forests_regular : Regular (fun w => forestsAt m (point r w)) := by
  refine regularSum (F := fun j w => (F m j:ℂ)*point r w^j)
    (by intro j; unfold point; fun_prop) c.forests.summable ?_
  intro j w hw
  rw [norm_mul,Complex.norm_natCast,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (c.point_le hw) j)
    (Nat.cast_nonneg _)

lemma germ_regular : Regular (germ m r) := by
  have sm := (summable_nat_add_iff 1).mpr c.forests.summable
  have t : Regular (fun w => treesAt m (point r w)) := by
    refine regularSum (F := fun j w => (B m m j:ℂ)*point r w^(j+1))
      (by intro j; unfold point; fun_prop) sm ?_
    intro j w hw
    rw [norm_mul,Complex.norm_natCast,norm_pow]
    have lt : B m m j ≤ F m (j+1) := (canonical m).T_le_F (j+1)
    exact mul_le_mul (by exact_mod_cast lt)
      (pow_le_pow_left₀ (norm_nonneg _) (c.point_le hw) _) (by positivity) (by positivity)
  have pd : Differentiable ℂ (point r) := by unfold point; fun_prop
  have map : MapsTo (point r) westCl smallDisc :=
    fun w hw => point_small c.positive.le c.small (le_trans hw width_pos.le)
  exact ⟨t.diff.add ((U_analytic m).comp pd.differentiableOn (map.mono_left west_sub)),
    t.cont.add ((U_analytic m).continuousOn.comp pd.continuous.continuousOn map)⟩

lemma eq_regular : Regular (fun w => Phi m r w (germ m r w)) := by
  have an (w : ℂ) (h : w ∈ westCl) := Phi_analytic_le m c.positive.le c.small
    (show w.re ≤ width from le_trans h width_pos.le) (germ m r w)
  constructor
  · intro w hw
    have d := (an w (west_sub hw)).differentiableAt
    have z := c.germ_regular.diff.differentiableAt (west_open.mem_nhds hw)
    exact (d.comp w (f := fun x => (x,germ m r x)) (differentiableAt_id.prodMk z)).differentiableWithinAt
  · intro w hw
    exact (an w hw).continuousAt.comp_continuousWithinAt
      (f := fun x => (x,germ m r x)) (continuousWithinAt_id.prodMk (c.germ_regular.cont w hw))

theorem circle : Circle m r η := by
  have a : Regular (fun w => Complex.exp (germ m r w)) :=
    ⟨c.germ_regular.diff.cexp,c.germ_regular.cont.cexp⟩
  refine ⟨c.positive,c.small,c.forests,?_,?_⟩
  · intro w _ hw
    exact a.identity c.forests_regular c.multiset (show w ∈ westCl from hw.le)
  · intro w _ hw
    have h := c.eq_regular.identity c.germ_regular c.fixed (show w ∈ westCl from hw.le)
    change Phi m r w (germ m r w) = germ m r w at h
    rw [Phi,add_comm] at h
    exact (add_right_cancel (show point r w * block m (point r w) (germ m r w) m +
      U m (point r w) = treesAt m (point r w) + U m (point r w) from h)).symm

end RealCircle
end KimPark.Sharp
