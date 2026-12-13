import Conjectures.KPWeightJets

/-! Positive radial coefficients permit one-sided difference quotients.
The small radius extracts a lower bound for the first degree. -/
noncomputable section
namespace KimPark.Sharp.Cert
open Real Finset Set
set_option maxHeartbeats 2300000


abbrev eps : ℝ := 0.0001
abbrev grow : ℝ := 1.01

def sec (m : ℕ) (s y : ℝ) (k : ℕ) :=
  100*(probe m s y grow 1 k - val m s y k)

def cost (m : ℕ) (s y v : ℝ) :=
  101*probe m s y grow v 0 - 100*probe m s y 1 v 0 -
    probe m s y eps v 0 + eps*val m s y 0

def charge (v : ℝ) (i : Idx) :=
  if i.1 = 0 then 0 else ((i.1:ℝ)+1)*v^i.2

variable {m : ℕ} {s y : ℝ} {t : Weights}

lemma secant (n : ℕ) : (n:ℝ) ≤ 100*(grow^n-1) := by
  have h := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ grow by norm_num [grow]) n
  unfold grow at *
  linarith

lemma AtRow.rad (g : AtRow m s y t) (h : s*grow ≤ 0.25) {k : ℕ} (hk : k ≤ 4) :
    ∃ r, HasSum (fun i => t.p i*(i.2:ℝ)^k*i.1) r ∧ r ≤ sec m s y k := by
  have a := g.probe_sum (by norm_num [grow]) h one_pos le_rfl hk
  simp only [one_pow,mul_one] at a
  refine bounded_mass ((a.sub (g.moment hk)).mul_left 100)
    (fun i => by have := t.nonneg i; positivity) ?_
  intro i
  have := t.nonneg i
  linear_combination t.p i*(i.2:ℝ)^k * secant i.1

lemma AtRow.leading (g : AtRow m s y t) :
    ∃ u, HasSum (fun i => if i.1 = 0 then t.p i*(i.2:ℝ)^2 else 0) u ∧
      probe m s y eps 1 2 - eps*val m s y 2 ≤ u := by
  have a := g.probe_sum (q := eps) (by norm_num [eps])
    (by unfold eps; linarith [g.pos,g.small]) one_pos le_rfl (k := 2) (by decide)
  simp only [one_pow,mul_one] at a
  obtain ⟨u,b,_⟩ := bounded_mass (g := fun i => if i.1 = 0 then t.p i*(i.2:ℝ)^2 else 0)
    t.m2 (fun i => by dsimp only; have := t.nonneg i; split <;> positivity)
    (fun i => by dsimp only; have := t.nonneg i; split <;> first | exact le_rfl | positivity)
  refine ⟨u,b,hasSum_le ?_ (a.sub ((g.moment (by decide : 2 ≤ 4)).mul_left eps)) b⟩
  intro i
  have := t.nonneg i
  split
  · rename_i h
    rw [h,pow_zero,mul_one]
    exact sub_le_self _ (by unfold eps; positivity)
  · rename_i h
    have e : eps^i.1 ≤ eps :=
      pow_le_of_le_one (by norm_num [eps]) (by norm_num [eps]) h
    linear_combination t.p i*(i.2:ℝ)^2 * e

lemma AtRow.sample (g : AtRow m s y t) {q v : ℝ} (pq : 0 < q)
    (hq : s*q ≤ 0.25) (pv : 0 < v) (hv : v ≤ 1) :
    HasSum (fun i => t.p i*q^i.1*v^i.2) (probe m s y q v 0) := by
  simpa only [pow_zero,mul_one] using g.probe_sum pq hq pv hv (by decide : 0 ≤ 4)

lemma AtRow.charge_bound (g : AtRow m s y t) (h : s*grow ≤ 0.25)
    {v : ℝ} (pv : 0 < v) (hv : v ≤ 1) :
    ∃ u, HasSum (fun i => t.p i*charge v i) u ∧ u ≤ cost m s y v := by
  have a := g.sample (by norm_num [grow]) h pv hv
  have b := g.sample (q := 1) one_pos (by simpa using g.small) pv hv
  have c := g.sample (q := eps) (by norm_num [eps]) (by unfold eps; linarith [g.pos,g.small]) pv hv
  simp only [one_pow,mul_one] at b
  rw [cost,← g.exact.1]
  refine bounded_mass ((((a.mul_left 101).sub (b.mul_left 100)).sub c).add (t.mass.mul_left eps))
    (fun i => by have := t.nonneg i; dsimp only [charge]; split <;> positivity) ?_
  intro i
  have p := t.nonneg i
  dsimp only [charge]
  split
  · rename_i e
    rw [e,pow_zero,pow_zero]
    unfold eps
    linarith
  · rename_i e
    have z := mul_le_mul (pow_le_of_le_one (by norm_num [eps] : 0 ≤ eps)
      (by norm_num [eps]) e) (pow_le_one₀ pv.le hv (n := i.2))
        (by positivity) (by norm_num [eps])
    have u := secant i.1
    have l : (1:ℝ) ≤ grow^i.1 := one_le_pow₀ (by norm_num [grow])
    linear_combination t.p i*v^i.2 * u + t.p i*v^i.2 * l + t.p i * z

end KimPark.Sharp.Cert
