import Tree

/-! Read adjacent digits together. At position i compare the ratios at i+1
and i+2, clearing their positive denominators. Index zero is excluded. -/

set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace KPGrowthWide
open Finset

def columns (f b u c : ℕ) : Rows
  | 0 => f
  | 1 => b
  | 2 => u
  | 3 => c
  | 4 => f >>> bits
  | 5 => b >>> bits
  | 6 => u >>> bits
  | _ => c >>> bits

def localStep (m i : ℕ) (a : Rows) :=
  step m (i+1) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7)

def testInc (m f b u c : ℕ) :=
  fold (fun i a => if i = 0 then 0 else if localStep m i a then 0 else 1)
    0 12 (columns f b u c) 0 N

private theorem passed {i : ℕ} (hi : i ≠ 0) (p : Bool)
    (e : (if 0+i = 0 then 0 else if p then 0 else 1 : ℕ) <<< (0*i) = 0) : p = true := by
  cases p <;> simp [hi] at *

private theorem read_step (m f b u c n : ℕ) (hn : 2 ≤ n) :
    localStep m (0+(n-1)) (fun j => coeff (columns f b u c j) (n-1)) =
    step m n (coeff f (n-1)) (coeff b (n-1)) (coeff u (n-1)) (coeff c (n-1))
      (coeff f n) (coeff b n) (coeff u n) (coeff c n) := by
  have shift (x : ℕ) : coeff (x >>> bits) (n-1) = coeff x n := by
    simpa only [mul_one, show 1+(n-1) = n by omega] using high_coeff x 1 (n-1)
  rw [zero_add]
  change step m (n-1+1) (coeff f (n-1)) (coeff b (n-1)) (coeff u (n-1)) (coeff c (n-1))
    (coeff (f >>> bits) (n-1)) (coeff (b >>> bits) (n-1))
    (coeff (u >>> bits) (n-1)) (coeff (c >>> bits) (n-1)) = _
  rw [shift,shift,shift,shift, Nat.sub_add_cancel (by omega : 1 ≤ n)]

theorem testInc_spec {m f b u c : ℕ} (test : testInc m f b u c = 0) :
    increases m f b u c := by
  rw [testInc, fold_eq _ _ _ _ _ _ (by decide : 1 ≤ N) (by decide),
      Finset.sum_eq_zero_iff] at test
  intro n hn hu
  rw [← read_step m f b u c n hn]
  exact passed (by omega : n-1 ≠ 0) _ (test (n-1) (mem_range.mpr (by omega)))

end KPGrowthWide
