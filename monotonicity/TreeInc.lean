import Tree

/-! Read adjacent digits together. At position i compare the ratios at i+1
and i+2, clearing their positive denominators. Index zero is excluded. -/

set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace KPGrowthWide
open Finset
open KPFinite (checks)

def columns (f b u c : ℕ) : Rows
  | 0 => f
  | 1 => b
  | 2 => u
  | 3 => c
  | 4 => f >>> bits
  | 5 => b >>> bits
  | 6 => u >>> bits
  | _ => c >>> bits

def localStep (i : ℕ) (u : Rows) : Bool :=
  let n := i+1
  decide (0 < u 0 ∧ 0 < u 4 ∧
    100 * n^2 * (u 3 * u 6) + u 6 * u 0 < 100 * n^2 * (u 5 * u 0) ∧
    n^2 * (u 7 * u 2) < n^2 * (u 1 * u 4) + 20 * (u 4 * u 2))

def testInc (f b u c : ℕ) :=
  fold (fun i a => if i = 0 then 0 else if localStep i a then 0 else 1)
    0 12 (columns f b u c) 0 N

private theorem allChecks {f : ℕ → Bool} (k : ℕ) (h : ∀ i, 1 ≤ i → i ≤ k → f i = true) :
    checks f k = true := by
  induction k with
  | zero => rfl
  | succ k ih => rw [checks, ih (fun i l u => h _ l (by omega)), h _ (by omega) le_rfl]; rfl

private theorem yes (i n : ℕ) (hi : 1 ≤ i) (h : Bool)
    (e : (if 0+i = 0 then 0 else if h then 0 else 1 : ℕ) <<< (0*n) = 0) : h = true := by
  cases h <;> simp [show i ≠ 0 by omega] at *

private def mixed (n fp bp gp ap fq bq gq aq : ℕ) : Bool :=
  decide (0 < fp ∧ 0 < fq ∧
    100 * n^2 * (ap * gq) + gq * fp < 100 * n^2 * (bq * fp) ∧
    n^2 * (aq * gp) < n^2 * (bp * fq) + 20 * (fq * gp))

theorem stepsEq (f b u c i : ℕ) :
    localStep i (fun j => coeff (columns f b u c j) i) = stepOK f b u c (i+1) := by
  have shift (x i : ℕ) : KPGrowthWide.coeff (x >>> KPGrowthWide.bits) i =
      KPGrowthWide.coeff x (i+1) := by
    simpa only [mul_one, add_comm 1 i] using high_coeff x 1 i
  have mid (f b u c : ℕ) : localStep i (fun j => coeff (columns f b u c j) i) =
      mixed (i+1) (coeff f i) (coeff b i) (coeff u i) (coeff c i)
      (coeff (f >>> bits) i) (coeff (b >>> bits) i) (coeff (u >>> bits) i) (coeff (c >>> bits) i) := by rfl
  rw [mid,shift,shift,shift,shift]
  rfl

theorem testInc_spec {f b u c : ℕ} (test : testInc f b u c = 0) :
    increases f b u c = true := by
  rw [testInc, fold_eq _ _ _ _ _ _ (by decide : 1 ≤ N) (by decide),
      Finset.sum_eq_zero_iff] at test
  refine allChecks (f := fun i => stepOK f b u c (i+1)) (N-1) ?_
  intro i hi hu
  have t := test i (mem_range.mpr (by unfold N at *; omega))
  have p := yes i i hi (localStep (0+i) (fun j => coeff (columns f b u c j) i)) t
  rw [zero_add,stepsEq] at p
  exact p

end KPGrowthWide
