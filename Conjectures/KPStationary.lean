import Conjectures.KPExpansion

/-! The value and the height derivative of the real implicit map are
the mass and first moment. This also supplies the supporting tangent
and monotonicity needed to check the four sides of a rational box. -/
noncomputable section
namespace KimPark.Sharp
open Real Set Filter Topology
set_option maxHeartbeats 1500000

def defect (m : ℕ) (s y : ℝ) := (Phi m s 0 y).re - y
def gradient (m : ℕ) (s y : ℝ) := (deriv (Phi m s 0) ↑y).re - 1

lemma defect_cont (m : ℕ) {s : ℝ} (p : 0 < s) (q : s ≤ 0.243) (y : ℝ) :
    ContinuousAt (Function.uncurry (defect m)) (s,y) := by
  let f (z : ℝ × ℝ) : ℂ × ℂ := (↑(log (z.1/s)),↑z.2)
  have hc : ContinuousAt f (s,y) := by unfold f; fun_prop (disch := simp [p.ne'])
  have le : (f (s,y)).1.re ≤ width := by simp [f,p.ne',width_pos.le]
  have h : ContinuousAt (Function.uncurry (Phi m s)) (f (s,y)) :=
    (Phi_analytic_le m p.le (by linarith) le (f (s,y)).2).continuousAt
  have t := (Complex.continuous_re.continuousAt.comp (h.comp (f := f) hc)).sub
    (continuous_snd.continuousAt (x := (s,y)))
  apply t.congr_of_eventuallyEq
  have l : ∀ᶠ z : ℝ × ℝ in 𝓝 (s,y), 0 < z.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds p)
  filter_upwards [l] with z hz
  simp only [Function.comp_apply,Function.uncurry,defect,f,Phi,point_real,
    exp_log (div_pos hz p),mul_div_cancel₀ _ p.ne']
  simp [point]

lemma defect_deriv (m : ℕ) {s : ℝ} (p : 0 < s) (q : s ≤ 0.243) (y : ℝ) :
    HasDerivAt (defect m s) (gradient m s y) y := by
  have a := (Phi_analytic_le m p.le (by linarith)
    (w := 0) width_pos.le (↑y)).curry_right.differentiableAt.hasDerivAt
  exact a.real_of_complex.sub (hasDerivAt_id' y)

lemma Generates.values {m : ℕ} {s y : ℝ} {e : Weights} (g : Generates m s 0 y e)
    (p : 0 < s) (q : s ≤ 0.243) :
    defect m s y = e.M-y ∧ gradient m s y = e.d₁-1 := by
  have h : (0:ℂ) ∈ upper := by simp [upper,Complex.mem_reProdIm,width_pos.le,pi_pos.le]
  have r := Generates.wave_sum (w := 0) g p.le (by linarith) h
  have df : Differentiable ℂ (Phi m s 0) :=
    fun z => (Phi_analytic_le m p.le (by linarith) (w := 0) width_pos.le z).curry_right.differentiableAt
  have a := r ↑y rfl
  have b := vertical_sum e df r ↑y rfl
  simp only [wave,phase,Complex.zero_im,Complex.ofReal_im,mul_zero,add_zero,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,mul_one] at a b
  rw [defect,gradient,a.unique (Complex.hasSum_ofReal.mpr e.mass),
    b.unique (Complex.hasSum_ofReal.mpr e.m1),Complex.ofReal_re,Complex.ofReal_re]
  exact ⟨rfl,rfl⟩

lemma inner_row (m : ℕ) {s : ℝ} (p : 0 < s) (q : s ≤ 0.243) (y : ℝ) :
    ∃ e, Generates m s 0 y e := by
  obtain ⟨b,t,g,z,_⟩ := positive_rows m p.le q y
  exact ⟨b,z.down_gen width_pos.le (by intro i; simp) le_rfl g⟩

lemma supporting_line (m : ℕ) {s c y : ℝ} (p : 0 < s) (q : s ≤ 0.243) (h : c ≤ y) :
    defect m s c + (y-c)*gradient m s c ≤ defect m s y := by
  obtain ⟨b,t,g,z,_⟩ := positive_rows m p.le q y
  obtain ⟨e,u⟩ := down_exists b (sub_nonneg.mpr h)
  have gc := (z.down_gen width_pos.le u h g).values p q
  have id : Down b b (y-y) := by intro i; simp
  have gy := (z.down_gen width_pos.le id le_rfl g).values p q
  rw [gc.1,gc.2,gy.1]
  linarith [u.estimates.2.2.2.1]

lemma gradient_mono (m : ℕ) {s r : ℝ} (p : 0 < s) (q : r ≤ 0.243)
    (le : s ≤ r) (y : ℝ) : gradient m s y ≤ gradient m r y := by
  have pr := p.trans_le le
  have pos := div_pos p pr
  let x := log (s/r)
  have neg : x ≤ 0 := log_nonpos pos.le ((div_le_one pr).mpr le)
  obtain ⟨t,g⟩ := inner_row m pr q y
  obtain ⟨b,eq⟩ := t.reweight (fun i => t.p i*exp (((i.1:ℝ)+1)*x))
    (fun i => mul_nonneg (t.nonneg i) (exp_pos _).le) (fun i =>
      mul_le_of_le_one_right (t.nonneg i)
        (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg)))
  have gb : Generates m s 0 y b := by
    intro u v hu hv
    have a := g (x+u) v (by linarith) hv
    have point_eq : point r ↑(0+x+u) = point s ↑(0+u) := by
      rw [point_real,point_real,zero_add,zero_add,exp_add,← mul_assoc,exp_log pos,
        mul_div_cancel₀ _ pr.ne']
    rw [Phi,← add_assoc,point_eq] at a
    apply a.congr_fun
    intro i
    rw [eq,mul_add,exp_add,mul_assoc (t.p i)]
  have lt (i) : b.p i ≤ t.p i := by
    rw [eq]
    exact mul_le_of_le_one_right (t.nonneg i)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg))
  rw [(gb.values p (le.trans q)).2,(g.values pr q).2]
  exact sub_le_sub (moments_mono lt).2.1 le_rfl

end KimPark.Sharp
