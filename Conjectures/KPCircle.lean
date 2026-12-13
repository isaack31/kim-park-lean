import Conjectures.KPInner
import Conjectures.KPPhi

/-! Identification with actual counting series on the inner circle.
Convergence of the forest series suffices for convergence of both series.
The two combinatorial functional identities are still inputs. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
open scoped ComplexConjugate
open Complex (I)
set_option maxHeartbeats 950000

def treesAt (m : ℕ) (z : ℂ) := ∑' j : ℕ, (B m m j:ℂ)*z^(j+1)
def forestsAt (m : ℕ) (z : ℂ) := ∑' j : ℕ, (F m j:ℂ)*z^j
def germ (m : ℕ) (r : ℝ) (w : ℂ) := treesAt m (point r w) + U m (point r w)

structure Circle (m : ℕ) (r η : ℝ) : Prop where
  positive : 0 < r
  small : r ≤ 0.25
  forests : HasSum (fun j : ℕ => (F m j:ℝ)*r^j) (exp η)
  multiset : ∀ w ∈ upper, w.re = 0 →
    Complex.exp (germ m r w) = forestsAt m (point r w)
  groups : ∀ w ∈ upper, w.re = 0 →
    treesAt m (point r w) = point r w * block m (point r w) (germ m r w) m

lemma trees_conj (m : ℕ) (z : ℂ) : treesAt m (conj z) = conj (treesAt m z) := by
  simp [treesAt,Complex.conj_tsum]
lemma forests_conj (m : ℕ) (z : ℂ) : forestsAt m (conj z) = conj (forestsAt m z) := by
  simp [forestsAt,Complex.conj_tsum]

namespace Circle
variable {m : ℕ} {r η : ℝ} (c : Circle m r η)
include c

lemma point_norm {w : ℂ} (e : w.re = 0) : ‖point r w‖ = r := by
  rw [point,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos c.positive,
    Complex.norm_exp,e,exp_zero,mul_one]

lemma forestSum {w : ℂ} (e : w.re = 0) :
    HasSum (fun j : ℕ => (F m j:ℂ)*point r w^j) (forestsAt m (point r w)) := by
  apply Summable.hasSum
  exact Summable.of_norm_bounded c.forests.summable (by
    intro j
    rw [norm_mul,Complex.norm_natCast,norm_pow,c.point_norm e])

lemma treeSum {w : ℂ} (e : w.re = 0) :
    HasSum (fun j : ℕ => (B m m j:ℂ)*point r w^(j+1)) (treesAt m (point r w)) := by
  apply Summable.hasSum
  have sm := (summable_nat_add_iff 1).mpr c.forests.summable
  refine Summable.of_norm_bounded sm ?_
  intro j
  rw [norm_mul,Complex.norm_natCast,norm_pow,c.point_norm e]
  have lt : B m m j ≤ F m (j+1) := (canonical m).T_le_F (j+1)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast lt) (pow_nonneg c.positive.le _)

lemma root {w : ℂ} (h : w ∈ upper) (e : w.re = 0) :
    Phi m r w (germ m r w) = germ m r w := by
  rw [Phi,← c.groups w h e,add_comm]
  rfl

lemma real_le {w : ℂ} (h : w ∈ upper) (e : w.re = 0) :
    (germ m r w).re ≤ η := by
  rw [← exp_le_exp,← Complex.norm_exp,c.multiset _ h e]
  exact (c.forestSum e).norm_le_of_bounded c.forests (fun j => by
    rw [norm_mul,Complex.norm_natCast,norm_pow,c.point_norm e])

lemma member (s : StripMap (Phi m r) η)
    (normD : ∀ w ∈ upper, w.re = 0 → ∀ a : ℂ, a.re ≤ η → ‖deriv (Phi m r w) a‖ ≤ 1)
    {w : ℂ} (h : w ∈ upper) (e : w.re = 0) : germ m r w ∈ window η := by
  refine inner_mem s h (normD w h e) (c.root h e) (c.real_le h e) ?_
  intro edge
  have i : (point r w).im = 0 := by
    rcases edge with u|u <;> simp [point,Complex.exp_im,u]
  have a : conj (point r w) = point r w := by apply Complex.ext <;> simp [i]
  have l : germ m r w = conj (germ m r w) := by
    rw [germ,map_add,← trees_conj,← U_conj,a]
  have b := congrArg Complex.im l
  rw [Complex.conj_im] at b
  linarith

def branch (c : Circle m r η) (s : StripMap (Phi m r) η)
    (normD : ∀ w ∈ upper, w.re = 0 → ∀ a : ℂ, a.re ≤ η → ‖deriv (Phi m r w) a‖ ≤ 1) :
    Branch (Phi m r) η := by
  have hw := inner_upper (show π/2 ∈ Icc (0:ℝ) π from ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
  exact s.lift ⟨_,hw,by simp; linarith [pi_pos],by simp; linarith [pi_pos],_,
    c.member s normD hw (by simp),c.root hw (by simp)⟩

lemma agrees (s : StripMap (Phi m r) η)
    (normD : ∀ w ∈ upper, w.re = 0 → ∀ a : ℂ, a.re ≤ η → ‖deriv (Phi m r w) a‖ ≤ 1)
    (b : Branch (Phi m r) η) {w : ℂ} (hw : w ∈ band) (e : w.re = 0) :
    b.Y w = germ m r w ∧ Complex.exp (b.Y w) = forestsAt m (point r w) := by
  have top (v : ℂ) (h : v ∈ upper) (u : v.re = 0) : b.Y v = germ m r v :=
    s.unique h (b.inside v h) (c.member s normD h u) (b.fixed v (upper_band h)) (c.root h u)
  rcases le_total w.im π with a|a
  · have h : w ∈ upper := ⟨hw.1,hw.2.1,a⟩
    rw [top w h e]
    exact ⟨rfl,c.multiset w h e⟩
  · have h := across_upper hw a
    have u : (across w).re = 0 := by rw [across_re,e]
    have eq := b.symmetry (across w) (upper_band h)
    rw [twice,top _ h u] at eq
    rw [eq,Complex.exp_conj,c.multiset _ h u,germ,germ,point_reflect,trees_conj,
      U_conj,forests_conj,map_add]
    simp

end Circle
end KimPark.Sharp
