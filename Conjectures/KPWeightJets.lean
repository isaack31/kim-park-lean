import Conjectures.KPMarking
import Conjectures.KPSamples

/-! Recover the four moments of a supported row by repeated
differentiation along a vertical line. -/
noncomputable section
namespace KimPark.Sharp.Cert
open Real Finset Set
set_option maxHeartbeats 2300000


variable {m : ℕ} {s y : ℝ} {t : Weights}

lemma AtRow.lift (g : AtRow m s y t) (k : ℕ) :
    ∃ b : Weights, ∀ i, b.p i = t.p i*(i.2:ℝ)^k := by
  let c (i : Idx) := t.p i*(i.2:ℝ)^k
  have p (i : Idx) : 0 ≤ c i := mul_nonneg (t.nonneg i) (by positivity)
  have sm (j : ℕ) : Summable (fun i => c i*(i.2:ℝ)^j) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (p i) (by positivity))
      ?_ (t.mass.summable.mul_right ((m:ℝ)^(k+j)))
    intro i
    rcases le_or_gt i.2 m with le|gt
    · unfold c
      rw [mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast le) _) (t.nonneg _)
    · simp [c,g.cap i gt]
  have h : Summable c := by simpa using sm 0
  have r : Summable (fun i => c i*i.2) := by simpa using sm 1
  exact ⟨⟨c,_,_,_,_,_,p,h.hasSum,r.hasSum,(sm 2).hasSum,(sm 3).hasSum,(sm 4).hasSum⟩,
    fun _ => rfl⟩

lemma AtRow.moment (g : AtRow m s y t) {k : ℕ} (h : k ≤ 4) :
    HasSum (fun i => t.p i*(i.2:ℝ)^k) (val m s y k) := by
  have d : ∀ z : ℂ, z.re = y → HasSum (fun i =>
      wave (t.p i*(i.2:ℝ)^k) (phase i 0 z.im)) (jet m s k z) := by
    induction k with
    | zero =>
      intro z e
      simpa only [jet,pow_zero,mul_one,Complex.zero_im] using
        (Generates.wave_sum (w := 0) g.gen g.pos.le g.small
          (by simp [upper,Complex.mem_reProdIm,width_pos.le,pi_pos.le]) z e)
    | succ k ih =>
      have der := jet_deriv m s (show k < 4 by omega)
      obtain ⟨b,eq⟩ := g.lift k
      have u := vertical_sum (f := jet m s k) (a := y) (θ := 0) b
        (fun z => (der z).differentiableAt) (by simpa only [eq] using ih (by omega))
      intro z e
      simpa only [eq,mul_assoc,pow_succ,(der z).deriv] using u z e
  have hh := Complex.hasSum_re (d y rfl)
  simp only [wave,phase,Complex.ofReal_im,mul_zero,add_zero,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,mul_one,Complex.ofReal_re] at hh
  exact hh

lemma AtRow.exact (g : AtRow m s y t) :
    t.M = val m s y 0 ∧ t.d₁ = val m s y 1 ∧ t.d₂ = val m s y 2 ∧
    t.d₃ = val m s y 3 ∧ t.d₄ = val m s y 4 := by
  exact ⟨t.mass.unique (by simpa using g.moment (k := 0) (by decide)),
    t.m1.unique (by simpa using g.moment (k := 1) (by decide)),
    t.m2.unique (g.moment (by decide)),t.m3.unique (g.moment (by decide)),
    t.m4.unique (g.moment (by decide))⟩

def probe (m : ℕ) (s y q v : ℝ) (k : ℕ) := val m (s*q) (y+log v) k / q

lemma AtRow.probe_sum (g : AtRow m s y t) {q v : ℝ} {k : ℕ}
    (pq : 0 < q) (hq : s*q ≤ 0.25) (pv : 0 < v) (hv : v ≤ 1) (hk : k ≤ 4) :
    HasSum (fun i => t.p i*q^i.1*v^i.2*(i.2:ℝ)^k) (probe m s y q v k) := by
  obtain ⟨e,l,a⟩ := g.scale pq hq
  obtain ⟨b,r,z⟩ := l.shrink (q := 1) one_pos le_rfl pv hv
  rw [mul_one] at r
  apply ((r.moment hk).div_const q).congr_fun
  intro i
  rw [z,a,one_pow,mul_one,pow_succ]
  field_simp

end KimPark.Sharp.Cert
