import Conjectures.KPStable

/-! The 1451-term window uses exactly the same decoder and uniqueness
theorems as the 90-term certificates in the main library. -/
namespace KPWide
open KimPark KimPark.Sharp KPFinite
open KPFinite.Window (wide)

def below (f b : Nat) : Bool :=
  checks (fun i => 1000 * wide.coeff b i < 2321 * wide.coeff f i) wide.N

theorem decodeInf {f b : ℕ} (h : wide.UnrestrictedRows f b) (n : ℕ) (hn : n ≤ wide.N) :
    forest n = wide.coeff f n ∧ groups n = wide.coeff b n :=
  unrestricted.unique (certified_unbounded h) n hn

theorem below_spec {f b : ℕ} (hf : wide.small f = true) (hb : wide.small b = true)
    (test : below f b = true) (n : ℕ) (hn : n ≤ wide.N) :
    1000 * wide.coeff b n < 2321 * wide.coeff f n := by
  by_cases hz : n = 0
  · rw [hz, small_zero hf, small_zero hb]; decide
  exact of_decide_eq_true (checks_spec test n (by omega) hn)

theorem low {m f : ℕ} {b : ℕ → ℕ} (h : wide.FiniteRows m f b)
    (lo : 1 ≤ m) (hi : m ≤ wide.N) (test : below f (b m) = true) (n : ℕ) (hn : n ≤ wide.N) :
    1000 * B m m n < 2321 * F m n := by
  obtain ⟨a,c⟩ := (canonical m).recurs.unique (certified h lo hi) n hn
  unfold F B
  rw [a,c m le_rfl]
  exact below_spec h.1 (h.small_group le_rfl) test n hn

theorem high {f b u : ℕ} {g : ℕ → ℕ} (hinf : wide.UnrestrictedRows f b)
    (h : wide.FiniteRows 11 u g) (test : below u b = true)
    (m n : ℕ) (hm : 11 ≤ m) (hn : n ≤ wide.N) :
    1000 * B m m n < 2321 * F m n := by
  have large := (mono (Nat.le_max_left m n) n).2
  rw [(diagonal _ n (Nat.le_max_right m n)).2,(decodeInf hinf n hn).2] at large
  have smallF := (mono hm n).1
  unfold F at smallF
  rw [((canonical 11).recurs.unique (certified h (by decide) (by decide)) n hn).1] at smallF
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 1000 large)
    (lt_of_lt_of_le (below_spec h.1 hinf.2.2.1 test n hn) (Nat.mul_le_mul_left 2321 smallF))

end KPWide
