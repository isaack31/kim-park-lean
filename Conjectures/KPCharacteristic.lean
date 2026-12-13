import Conjectures.KPFromReal
import Conjectures.KPBlockGap

/-! The characteristic equations and the strict finite-palette correction
follow from the same real data that give the continuation. -/
noncomputable section
namespace KimPark.Sharp.RealData
open Real Set
open scoped ComplexConjugate
set_option maxHeartbeats 1300000

variable {m : ℕ} {r η : ℝ} (d : RealData m r η)
include d

lemma germ_eq : germ m r 0 = ↑η := by
  have b := bounds_of_real d.series.positive.le d.series.small d.low d.high d.coefficients
  have c := d.series.circle
  have h : (0:ℂ) ∈ upper := by simp [upper,Complex.mem_reProdIm,width_pos.le,pi_pos.le]
  have e := c.root h rfl
  have real : (germ m r 0).im = 0 := by
    have hc : conj (germ m r 0) = germ m r 0 := by
      simp only [germ,map_add,← trees_conj,← U_conj]
      simp [point]
    have hi := congrArg Complex.im hc
    rw [Complex.conj_im] at hi
    linarith
  have a := (b.real_fixed h rfl (c.real_le h rfl) real e).1
  have ge : germ m r 0 = ↑η := Complex.ext a real
  exact ge

lemma characteristic :
    Phi m r 0 η = η ∧ deriv (Phi m r 0) η = 1 := by
  have b := bounds_of_real d.series.positive.le d.series.small d.low d.high d.coefficients
  have c := d.series.circle
  have h : (0:ℂ) ∈ upper := by simp [upper,Complex.mem_reProdIm,width_pos.le,pi_pos.le]
  have ge := d.germ_eq
  have e := c.root h rfl
  rw [ge] at e
  obtain ⟨t,u⟩ := b.rows 0 h η le_rfl
  have dl := (u.edge rfl).1
  have dh := u.slope
  have one : t.d₁ = 1 := by
    simp [excess] at dl dh
    linarith
  have v := t.vertical (η:ℂ) rfl
  have sm := Complex.hasSum_ofReal.mpr t.m1
  rw [one] at sm
  refine ⟨e,?_⟩
  apply v.unique
  simpa [wave,phase] using sm

theorem correction (hm : 1 ≤ m) :
    η - exp (-η) ≥ cycleSum (B m m) r + r^(m+1) := by
  have p := d.series.positive
  obtain ⟨eq,der⟩ := d.characteristic
  have g : (r:ℂ)*rate m r η m = 1 := by
    have dy := ((block_derivative m r η m).const_mul (r:ℂ)).const_add (U m r)
    change deriv (fun v => Phi m r 0 v) η = 1 at der
    simp only [Phi,point,Complex.exp_zero,mul_one] at der
    exact dy.deriv.symm.trans der
  rw [rate,if_neg (by omega),← Complex.ofReal_exp] at g
  have gd := congrArg Complex.re g
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.one_re] at gd
  have v : r*(block m r η (m-1)).re = exp (-η) := by
    rw [exp_neg]
    field_simp
    linarith
  simp only [Phi,point,Complex.exp_zero,mul_one,U_real] at eq
  have re := congrArg Complex.re eq
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at re
  have gap := singleton_gap (A := fun j => (block m r η j).re)
    (X := fun i => (factor m r η i).re) p.le (by simp [block])
    (factor_lower m p.le d.series.small d.low d.series.forests.summable)
    (real_block_rec m r η) (m-1)
  rw [Nat.sub_add_cancel hm] at gap
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_left gap p.le]

end KimPark.Sharp.RealData
