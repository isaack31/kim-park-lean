import Conjectures.KPPaletteTail

/-! Exact formulas for the first four moments in a logarithmic marking.
The factorial moments vanish above capacity, including at m = 3. -/
noncomputable section
namespace KimPark.Sharp.Cert
open Real Finset Set
set_option maxHeartbeats 2300000


def part (m : ℕ) (s : ℝ) (i : ℕ) (z : ℂ) :=
  if i ≤ m then (s:ℂ)*Complex.exp z ^ i * block m s z (m-i) else 0

def jet (m : ℕ) (s : ℝ) (k : ℕ) (z : ℂ) :=
  let p := fun i => part m s i z
  match k with
  | 0 => Phi m s 0 z
  | 1 => p 1
  | 2 => p 1 + p 2
  | 3 => p 1 + 3*p 2 + p 3
  | _ => p 1 + 7*p 2 + 6*p 3 + p 4

def val (m : ℕ) (s y : ℝ) (k : ℕ) := (jet m s k y).re

lemma part_deriv (m : ℕ) (s : ℝ) (i : ℕ) (z : ℂ) :
    HasDerivAt (part m s i) (i*part m s i z + part m s (i+1) z) z := by
  by_cases h : i ≤ m
  · have d := ((((Complex.hasDerivAt_exp z).pow i).const_mul (s:ℂ))).mul
      (block_derivative m s z (m-i))
    unfold part
    simp only [if_pos h]
    convert d using 1
    unfold rate
    cases i with
    | zero =>
      by_cases a : m = 0
      · simp [a]
      · simp [a,show 1 ≤ m by omega]; ring
    | succ i =>
      by_cases a : i+1 = m
      · subst m
        simp [pow_succ]
        ring
      · simp only [if_pos (show i+1+1 ≤ m by omega),if_neg (show m-(i+1) ≠ 0 by omega),
          show m-(i+1)-1 = m-(i+1+1) by omega,Nat.add_sub_cancel,Pi.pow_apply,pow_succ]
        ring
  · unfold part
    simp only [if_neg h,if_neg (show ¬i+1 ≤ m by omega),mul_zero,add_zero]
    exact hasDerivAt_const _ _

lemma jet_deriv (m : ℕ) (s : ℝ) {k : ℕ} (h : k < 4) (z : ℂ) :
    HasDerivAt (jet m s k) (jet m s (k+1) z) z := by
  have d := part_deriv m s
  interval_cases k
  · have f := (d 0 z).const_add (U m s)
    change HasDerivAt (fun z => Phi m s 0 z) (part m s 1 z) z
    simpa [Phi,point,show part m s 0 =
      (fun z => (s:ℂ)*block m s z m) by funext z; simp [part]] using f
  · simpa [jet] using d 1 z
  · change HasDerivAt (fun z => part m s 1 z + part m s 2 z) _ z
    convert (d 1 z).add (d 2 z) using 1
    simp [jet]; ring
  · change HasDerivAt (fun z => part m s 1 z + 3*part m s 2 z + part m s 3 z) _ z
    convert ((d 1 z).add ((d 2 z).const_mul 3)).add (d 3 z) using 1
    simp [jet]; ring

lemma values (m : ℕ) (s y : ℝ) :
    defect m s y = val m s y 0-y ∧ gradient m s y = val m s y 1-1 := by
  refine ⟨rfl,?_⟩
  have h : deriv (Phi m s 0) ↑y = jet m s 1 y := (jet_deriv m s (k := 0) (by decide) y).deriv
  rw [gradient,h]; rfl

def mark (m : ℕ) (s y : ℝ) (i : ℕ) :=
  if i ≤ m then s*exp y ^ i * rb m s y (m-i) else 0

lemma part_real (m : ℕ) (s y : ℝ) (i : ℕ) :
    (part m s i y).re = mark m s y i := by
  unfold part mark
  split
  · rw [← Complex.ofReal_exp,← Complex.ofReal_pow,← Complex.ofReal_mul]
    simp only [rb,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  · rfl

lemma val_eq (m : ℕ) (s y : ℝ) :
    let l := mark m s y
    val m s y 0 = cycleSum (B m m) s + s*rb m s y m ∧
    val m s y 1 = l 1 ∧ val m s y 2 = l 1 + l 2 ∧
    val m s y 3 = l 1 + 3*l 2 + l 3 ∧
    val m s y 4 = l 1 + 7*l 2 + 6*l 3 + l 4 := by
  simp [val,jet,Phi,point,U_real,rb,Complex.mul_re,part_real]

end KimPark.Sharp.Cert
