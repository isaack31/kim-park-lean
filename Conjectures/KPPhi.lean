import Conjectures.KPHolomorphicCycles
import Conjectures.KPBranch

/-! The finite palette implicit map of Section 1. Expanding the derivative
in the marking variable gives (n+1) B_{n+1} = Σ_{k=1}^{n+1} F_k B_{n+1-k},
where F₁ = exp y and F_k = F(z^k) for k ≥ 2. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
open scoped ComplexConjugate
open Complex (I)
set_option maxHeartbeats 1300000

def point (r : ℝ) (w : ℂ) := (r:ℂ)*Complex.exp w

lemma point_small {r : ℝ} (p : 0 ≤ r) (q : r ≤ 0.25) {w : ℂ} (h : w.re ≤ width) :
    point r w ∈ smallDisc := by
  change ‖point r w‖ < 0.26
  rw [point,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p,Complex.norm_exp]
  have hw := exp_le_exp.mpr h
  rw [exp_width] at hw
  nlinarith

lemma point_size {r : ℝ} (p : 0 ≤ r) (q : r ≤ 0.25) {w : ℂ} (h : w ∈ band) :
    point r w ∈ smallDisc := point_small p q h.1.2

lemma point_reflect (r : ℝ) (w : ℂ) : point r (across w) = conj (point r w) := by
  simp [point,across,Complex.exp_add,Complex.exp_conj,Complex.exp_two_pi_mul_I]

def block (m : ℕ) (z y : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => (Complex.exp y * block m z y n +
      ∑ i : Fin n, smallForest m i.val z * block m z y (n-1-i.val)) * (n+1:ℂ)⁻¹
termination_by n => n
decreasing_by all_goals omega

def Phi (m : ℕ) (r : ℝ) (w y : ℂ) := U m (point r w) +
  point r w * block m (point r w) y m

lemma block_conj (m : ℕ) (z y : ℂ) (j : ℕ) :
    block m (conj z) (conj y) j = conj (block m z y j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [block]
    | succ n =>
      simp only [block.eq_2]
      simp only [map_mul,map_add,map_sum,map_inv₀,map_one,map_natCast,Complex.exp_conj,
        ih n (by omega),smallForest,repeat_conj]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      rw [ih _ (by omega)]

lemma Phi_reflect (m : ℕ) (r : ℝ) (w y : ℂ) :
    Phi m r (across w) (conj y) = conj (Phi m r w y) := by
  simp [Phi,point_reflect,block_conj]

lemma block_analytic (m : ℕ) {r : ℝ} {w : ℂ} (h : point r w ∈ smallDisc)
    (y : ℂ) (j : ℕ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => block m (point r p.1) p.2 j) (w,y) := by
  have hp : AnalyticAt ℂ (fun p : ℂ × ℂ => point r p.1) (w,y) :=
    analyticAt_const.mul (analyticAt_cexp.comp analyticAt_fst)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp only [block]; exact analyticAt_const
    | succ n =>
      simp only [block.eq_2]
      refine AnalyticAt.mul (AnalyticAt.add ((analyticAt_cexp.comp analyticAt_snd).mul
        (ih n (by omega))) ?_) analyticAt_const
      apply Finset.analyticAt_fun_sum
      intro i _
      exact (((smallForest_analytic m i.val).analyticAt (discOpen.mem_nhds h)).comp (f := fun p : ℂ × ℂ => point r p.1) (x := (w,y)) hp).mul
        (ih _ (by omega))

theorem Phi_analytic_le (m : ℕ) {r : ℝ} (p : 0 ≤ r) (q : r ≤ 0.25)
    {w : ℂ} (hw : w.re ≤ width) (y : ℂ) :
    AnalyticAt ℂ (Function.uncurry (Phi m r)) (w,y) := by
  have h := point_small p q hw
  have hp : AnalyticAt ℂ (fun p : ℂ × ℂ => point r p.1) (w,y) :=
    analyticAt_const.mul (analyticAt_cexp.comp analyticAt_fst)
  exact (((U_analytic m).analyticAt (discOpen.mem_nhds h)).comp (f := fun p : ℂ × ℂ => point r p.1) (x := (w,y)) hp).add
    (hp.mul (block_analytic m h y m))

theorem Phi_analytic (m : ℕ) {r : ℝ} (p : 0 ≤ r) (q : r ≤ 0.25)
    {w : ℂ} (hw : w ∈ band) (y : ℂ) :
    AnalyticAt ℂ (Function.uncurry (Phi m r)) (w,y) := Phi_analytic_le m p q hw.1.2 y

end KimPark.Sharp
