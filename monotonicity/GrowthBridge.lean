import KPGrowthWide
import Conjectures.KPCriticalLower

/-! The common recurrence theorem identifies every decoded coefficient with
a quotient count. Only the two-sided comparison is specific to growth. -/
namespace KPGrowthWide
open KimPark KimPark.Sharp
open KPFinite.Window (growth)

def Bounds (m f b u c n : ℕ) : Prop :=
  coeff f n ≤ F m n ∧ F m n ≤ coeff u n ∧
  coeff b n ≤ B m m n ∧ B m m n ≤ coeff c n

private theorem quotient {m f b u c j : ℕ} (h : Bounds m f b u c j)
    (pos : 0 < coeff f j) :
    (coeff b j : ℝ) / coeff u j ≤ (KimPark.ratio m (j+1) : ℝ) ∧
    (KimPark.ratio m (j+1) : ℝ) ≤ (coeff c j : ℝ) / coeff f j := by
  rw [realRatio]
  obtain ⟨a,d,e,g⟩ := h
  constructor
  · exact div_le_div₀ (by positivity) (by exact_mod_cast e)
      (by exact_mod_cast pos.trans_le a) (by exact_mod_cast d)
  · exact div_le_div₀ (by positivity) (by exact_mod_cast g)
      (by exact_mod_cast pos) (by exact_mod_cast a)

def Growth (m n : ℕ) : Prop :=
  (1:ℝ)/100 < (n:ℝ)^2 * ((KimPark.ratio m (n+1):ℝ) - (KimPark.ratio m n:ℝ)) ∧
  (n:ℝ)^2 * ((KimPark.ratio m (n+1):ℝ) - (KimPark.ratio m n:ℝ)) < 20

private theorem fromBounds {m f b u c n : ℕ} (hn : 2 ≤ n) (hu : n ≤ N)
    (bounds : ∀ i ≤ N, Bounds m f b u c i) (test : increases f b u c) :
    Growth m n := by
  have check := test n hn hu
  unfold step at check
  obtain ⟨p,q,lo,hi⟩ := of_decide_eq_true check
  have rp := quotient (bounds (n-1) (by omega)) p
  have rq := quotient (bounds n hu) q
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at rp
  have fp : (0:ℝ) < coeff f (n-1) := by exact_mod_cast p
  have fq : (0:ℝ) < coeff f n := by exact_mod_cast q
  have gp : (0:ℝ) < coeff u (n-1) := by
    exact_mod_cast p.trans_le ((bounds _ (show n-1 ≤ N by omega)).1.trans (bounds _ (show n-1 ≤ N by omega)).2.1)
  have gq : (0:ℝ) < coeff u n := by
    exact_mod_cast q.trans_le ((bounds n hu).1.trans (bounds n hu).2.1)
  constructor
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_sub rq.1 rp.2) (sq_nonneg _))
    rw [div_sub_div _ _ gq.ne' fp.ne', ← mul_div_assoc,
        div_lt_div_iff₀ (by norm_num) (mul_pos gq fp)]
    have e : 100*(n:ℝ)^2*((coeff c (n-1) : ℝ)*coeff u n) + (coeff u n:ℝ)*coeff f (n-1) <
        100*(n:ℝ)^2*((coeff b n:ℝ)*coeff f (n-1)) := by exact_mod_cast lo
    linarith only [e]
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub rq.2 rp.1) (sq_nonneg _)) ?_
    rw [div_sub_div _ _ fq.ne' gp.ne', ← mul_div_assoc, div_lt_iff₀ (mul_pos fq gp)]
    have e : (n:ℝ)^2*((coeff c n:ℝ)*coeff u (n-1)) <
        (n:ℝ)^2*((coeff b (n-1):ℝ)*coeff f n) + 20*((coeff f n:ℝ)*coeff u (n-1)) := by
      exact_mod_cast hi
    linarith only [e]

theorem finiteInc {m f : ℕ} {b : ℕ → ℕ} (h : growth.FiniteRows m f b)
    (lo : 1 ≤ m) (hi : m ≤ N) (test : increases f (b m) f (b m))
    (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ N) : Growth m n := by
  refine fromBounds hn hu ?_ test
  intro i hi'
  obtain ⟨e,g⟩ := (canonical m).recurs.unique (certified h lo hi) i hi'
  exact ⟨e.ge,e.le,(g _ le_rfl).ge,(g _ le_rfl).le⟩

theorem mixedInc {f b u : ℕ} {g : ℕ → ℕ} (hinf : growth.UnrestrictedRows f b)
    (h : growth.FiniteRows 18 u g) (test : increases u (g 18) f b)
    (m n : ℕ) (hm : 18 ≤ m) (hn : 2 ≤ n) (hu : n ≤ N) : Growth m n := by
  refine fromBounds hn hu ?_ test
  intro i hi
  have large := mono (Nat.le_max_left m i) i
  have e := diagonal (max m i) i (Nat.le_max_right m i)
  have inf := unrestricted.unique (certified_unbounded hinf) i hi
  rw [e.1,e.2,inf.1,inf.2] at large
  have small := mono hm i
  have p := (canonical 18).recurs.unique (certified h (by decide) (by decide)) i hi
  unfold F B at small
  rw [p.1,p.2 18 le_rfl] at small
  exact ⟨small.1,large.1,small.2,large.2⟩

end KPGrowthWide
