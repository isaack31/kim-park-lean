import Conjectures.KPRecurrences

/-! Initial coefficients determined by the two weight recurrences. -/
namespace KimPark
open KPLower KPFinite

theorem initial_values {F : Seq} {B : ℕ → Seq} {m : ℕ}
    (hm : 3 ≤ m) (f0 : F 0 = 1) (b0 : ∀ j, B j 0 = 1)
    (hF : ∀ n, n * F n = msetTerm (Z (B m)) F n)
    (hB : ∀ j n, n * B j n = evalSum (fun i =>
      evalSum (fun k => i * F i * B (j-k) (n-i*k)) (min j (n/i))) n) :
    F 1 = 1 ∧ F 2 = 2 ∧ F 3 = 5 ∧ B m 1 = 1 := by
  have f1 : F 1 = 1 := by
    have e := hF 1
    change 1 * F 1 = 0 + (0 + 1 * B m 0 * F 0) at e
    simpa [f0,b0] using e
  have first (j : ℕ) (hj : 1 ≤ j) : B j 1 = 1 := by
    have e := hB j 1
    simp only [evalSum, min_eq_right hj] at e
    simpa [b0,f1] using e
  have b1 := first m (by omega)
  have f2 : F 2 = 2 := by
    have e := hF 2
    change 2 * F 2 = 0 + (0 + 1 * B m 0 * F 1 + 1 * B m 0 * F 0) +
      (0 + 2 * B m 1 * F 0) at e
    rw [b0,b1,f0,f1] at e
    omega
  have b2 : B m 2 = 3 := by
    have e := hB m 2
    simp only [evalSum, show 2 / 2 = 1 by decide,
      min_eq_right (show 2 ≤ m by omega), min_eq_right (show 1 ≤ m by omega)] at e
    change 2 * B m 2 = 0 +
      (0 + 1 * F 1 * B (m-1) 1 + 1 * F 1 * B (m-2) 0) +
      (0 + 2 * F 2 * B (m-1) 0) at e
    rw [first (m-1) (by omega),b0,b0,f1,f2] at e
    omega
  have f3 : F 3 = 5 := by
    have e := hF 3
    change 3 * F 3 = 0 +
      (0 + 1 * B m 0 * F 2 + 1 * B m 0 * F 1 + 1 * B m 0 * F 0) +
      (0 + 2 * B m 1 * F 1) + (0 + 3 * B m 2 * F 0) at e
    rw [b0,b1,b2,f0,f1,f2] at e
    omega
  exact ⟨f1,f2,f3,b1⟩

end KimPark
