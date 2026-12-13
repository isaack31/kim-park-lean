import Lean

/-! Packed Kim–Park certificates. All three windows use the same polynomial
operations. KPDecode proves the no-carry bounds and decodes the identities
in each window. Candidate digits have no role in the soundness argument. -/
namespace KPFinite

set_option maxHeartbeats 0
set_option maxRecDepth 8000

/-- The three proof ranges use the same coefficient identities. -/
inductive Window | narrow | wide | growth

def Window.N : Window → Nat | .narrow => 89 | .wide => 1450 | .growth => 2200
def Window.bits : Window → Nat | .narrow => 400 | .wide => 6100 | .growth => 9152
def Window.limit : Window → Nat | .narrow => 184 | .wide => 3025 | .growth => 4544

/-- Untrusted numeral generator. Palette zero denotes the unrestricted
recurrence. Only the resulting numerals enter the kernel checks. -/
def candidate (m n : Nat) : Array Nat × Array Nat := Id.run do
  let mut f := #[1]
  let mut b := #[1]
  let mut rows := Array.replicate (m+1) #[1]
  let mut σ := Array.replicate (n+1) 0
  let mut τ := σ
  for i in [1:n+1] do
    for j in [1:n/i+1] do
      σ := σ.modify (j*i) (· + i*b[i-1]!)
    let mut x := 0
    for j in [1:i+1] do x := x + σ[j]! * f[i-j]!
    f := f.push (x/i)
    if m == 0 then
      for j in [1:n/i+1] do
        τ := τ.modify (j*i) (· + i*f[i]!)
      let mut y := 0
      for j in [1:i+1] do y := y + τ[j]! * b[i-j]!
      b := b.push (y/i)
    else
      rows := rows.modify 0 (·.push 0)
      for s in [1:m+1] do
        let mut y := 0
        for t in [1:s+1] do
          let r := rows[s-t]!
          for j in [:i/t+1] do y := y + f[j]! * r[i-j*t]!
        rows := rows.modify s (·.push (y/s))
      b := rows[m]!
  return (f,b)

open Lean Elab Term in
elab "kpRow!" cfg:ident m:num col:num : term => do
  let w ← match cfg.getId with
    | `narrow => pure Window.narrow
    | `wide => pure Window.wide
    | `growth => pure Window.growth
    | _ => throwError "expected narrow, wide or growth"
  let (f, b) := candidate m.getNat w.N
  let row := if col.getNat == 0 then f else b
  return mkRawNatLit (row.foldr (fun x z => (z <<< w.bits) + x) 0)

/-- Sum over the positive indices 1 through n. -/
def evalSum (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | i+1 => evalSum f i + f (i+1)

/-- a (X^s + X^(2s) + ... + X^(ns)), where s is measured in bits. -/
def repeated (a s : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => (repeated a s n + a) <<< s

def checks (p : Nat → Bool) : Nat → Bool
 | 0 => true
 | n+1 => checks p n && p (n+1)

theorem checks_spec {p : Nat → Bool} {n : Nat} (h : checks p n = true) :
    ∀ i, 1 ≤ i → i ≤ n → p i = true := by
  induction n with
  | zero => intro i hi hi'; omega
  | succ n ih =>
    rw [checks, Bool.and_eq_true] at h
    intro i hi hi'
    by_cases he : i = n+1
    · exact he.symm ▸ h.2
    · exact ih h.1 i hi (by omega)

namespace Window
variable (w : Window)

def coeff (u i : Nat) : Nat := (u >>> (w.bits*i)) % (1 <<< w.bits)
def cut (u : Nat) : Nat := u % (1 <<< (w.bits*(w.N+1)))

/-- The Euler derivative of a series. -/
def deriv (u : Nat) : Nat :=
  evalSum (fun i => (i * w.coeff u i) <<< (w.bits*i)) w.N

/-- Sum of i*uᵢ X^(ik) over i,k ≥ 1 and ik ≤ w.N. -/
def lambert (u : Nat) : Nat :=
  evalSum (fun i => repeated (i * w.coeff u i) (w.bits*i) (w.N / i)) w.N

/-- Truncated substitution of X^k for X. Used only for k ≥ 1. -/
def expand (u k : Nat) : Nat :=
  w.coeff u 0 + evalSum (fun i => w.coeff u i <<< (w.bits*(i*k))) (w.N / k)

/-- Right hand side of j Bⱼ = ∑ₖ F(X^k) Bⱼ₋ₖ. -/
def newton (u : Nat) (b : Nat → Nat) (j : Nat) : Nat :=
  w.cut (evalSum (fun k => w.expand u k * b (j-k)) j)

/-- Compute a candidate prefix of group series. Exact division is
checked separately by multiplying the candidate back by j. -/
def build (u : Nat) : Nat → Nat → Nat
 | 0 => fun j => if j == 0 then 1 else 0
 | j+1 => fun k => if k == j+1 then w.newton u (build u j) (j+1) / (j+1)
                  else build u j k

def small (u : Nat) : Bool :=
  w.cut u == u && w.coeff u 0 == 1 &&
  checks (fun i => w.coeff u i < (1 <<< w.limit)) w.N

def forestsOK (f b : Nat) : Bool :=
  w.small f && w.deriv f == w.cut (f * w.lambert (b <<< w.bits))

def groupsOK (m f : Nat) (b : Nat → Nat) : Bool :=
  b 0 == 1 && checks (fun j => w.small (b j) && j * b j == w.newton f b j) m

/-- Exact, packed Newton identities and forest derivative for finite m. -/
def FiniteRows (m f : Nat) (b : Nat → Nat) : Prop :=
  w.small f = true ∧ w.deriv f = w.cut (f * w.lambert (b m <<< w.bits)) ∧ b 0 = 1 ∧
  ∀ j, 1 ≤ j → j ≤ m → w.small (b j) = true ∧ j * b j = w.newton f b j

/-- Exact, packed derivatives for unrestricted groups. The Lambert sum
omits the constant term of f, as required for nonempty forests. -/
def UnrestrictedRows (f b : Nat) : Prop :=
  w.small f = true ∧ w.deriv f = w.cut (f * w.lambert (b <<< w.bits)) ∧
  w.small b = true ∧ w.deriv b = w.cut (b * w.lambert f)

variable {w}

theorem finite_spec {m f : Nat} {b : Nat → Nat}
    (h : w.forestsOK f (b m) = true) (g : w.groupsOK m f b = true) :
    w.FiniteRows m f b := by
  simp only [forestsOK, groupsOK, Bool.and_eq_true, beq_iff_eq] at h g
  refine ⟨h.1, h.2, g.1, ?_⟩
  intro j hj hj'
  simpa only [Bool.and_eq_true, beq_iff_eq] using checks_spec g.2 j hj hj'

end Window

open Window (narrow)

abbrev N := narrow.N
abbrev coeff := narrow.coeff

def marginOK (f b start : Nat) : Bool :=
  checks (fun i => 101 * coeff f (start+i) < 50 * coeff b (start+i)) (N-start)

theorem margin_spec {f b start : Nat} (h : marginOK f b start = true)
    (n : Nat) (lo : start < n) (hi : n ≤ N) : 101 * coeff f n < 50 * coeff b n := by
  unfold marginOK at h
  have e := checks_spec h (n-start) (by omega) (by omega)
  simpa only [decide_eq_true_eq, show start + (n-start) = n by omega] using e

def fInf : Nat := kpRow! narrow 0 0
def bInf : Nat := kpRow! narrow 0 1

theorem rowsInf : narrow.UnrestrictedRows fInf bInf :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def f3 : Nat := kpRow! narrow 3 0
def b3 := narrow.build f3 3
theorem rows3 : narrow.FiniteRows 3 f3 b3 :=
  Window.finite_spec (by decide +kernel) (by decide +kernel)

def f4 : Nat := kpRow! narrow 4 0
def b4 := narrow.build f4 4
theorem rows4 : narrow.FiniteRows 4 f4 b4 :=
  Window.finite_spec (by decide +kernel) (by decide +kernel)

def f5 : Nat := kpRow! narrow 5 0
def b5 := narrow.build f5 5
theorem rows5 : narrow.FiniteRows 5 f5 b5 :=
  Window.finite_spec (by decide +kernel) (by decide +kernel)

theorem threshold :
    coeff (b3 3) 10 = 34395 ∧ 2 * coeff f3 10 = 34400 ∧
    coeff (b3 3) 11 = 123998 ∧ 2 * coeff f3 11 = 122806 := by decide +kernel

/-- All cases except the unique minimum at m=3, j=11. -/
theorem finiteInequalities :
    marginOK f3 (b3 3) 11 = true ∧ marginOK f4 (b4 4) 10 = true ∧
    marginOK fInf (b5 5) 10 = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end KPFinite
