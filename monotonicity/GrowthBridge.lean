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

/-- Normalized difference of the original quotient counts. -/
noncomputable def changeAt (m n : ℕ) : ℝ :=
  (n:ℝ)^2 * ((KimPark.ratio m (n+1):ℝ) - (KimPark.ratio m n:ℝ))

def Growth (m n : ℕ) : Prop :=
  (m = 4 ∧ (n = 5 ∨ n = 6)) ∨ (25/42 < changeAt m n ∧ changeAt m n < 480/133)

/-- Both extremizers are checked from the small independently decoded row. -/
theorem four : changeAt 4 5 = 25/42 ∧ changeAt 4 6 = 480/133 := by
  have t := (canonical 4).recurs.unique (certified KPFinite.rows4 (by decide) (by decide))
  have a : F 4 4 = 14 ∧ B 4 4 4 = 25 ∧ F 4 5 = 42 ∧ B 4 4 5 = 76 ∧
      F 4 6 = 133 ∧ B 4 4 6 = 254 := by
    unfold F B
    rw [(t 4 (by decide)).1,(t 4 (by decide)).2 4 le_rfl,(t 5 (by decide)).1,
      (t 5 (by decide)).2 4 le_rfl,(t 6 (by decide)).1,(t 6 (by decide)).2 4 le_rfl]
    decide +kernel
  obtain ⟨f,g,h,i,j,k⟩ := a
  unfold changeAt
  rw [realRatio 4 5,realRatio 4 4,realRatio 4 6]
  norm_num [show (5:ℕ) = 4+1 from rfl, f,g,h,i,j,k]

private theorem fromBounds {m r f b u c n : ℕ} (palette : r = 4 → m = 4) (hn : 2 ≤ n) (hu : n ≤ N)
    (bounds : ∀ i ≤ N, Bounds m f b u c i) (test : increases r f b u c) :
    Growth m n := by
  have check := test n hn hu
  unfold step at check
  rcases of_decide_eq_true check with ⟨eq,h⟩|⟨p,q,lo,hi⟩
  · exact Or.inl ⟨palette eq,h⟩
  right
  unfold changeAt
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
    have e : 42*(n:ℝ)^2*((coeff c (n-1) : ℝ)*coeff u n) + 25*((coeff u n:ℝ)*coeff f (n-1)) <
        42*(n:ℝ)^2*((coeff b n:ℝ)*coeff f (n-1)) := by exact_mod_cast lo
    linarith only [e]
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub rq.2 rp.1) (sq_nonneg _)) ?_
    rw [div_sub_div _ _ fq.ne' gp.ne', ← mul_div_assoc, div_lt_div_iff₀ (mul_pos fq gp) (by norm_num)]
    have e : 133*(n:ℝ)^2*((coeff c n:ℝ)*coeff u (n-1)) <
        133*(n:ℝ)^2*((coeff b (n-1):ℝ)*coeff f n) + 480*((coeff f n:ℝ)*coeff u (n-1)) := by
      exact_mod_cast hi
    linarith only [e]

theorem finiteInc {m f : ℕ} {b : ℕ → ℕ} (h : growth.FiniteRows m f b)
    (lo : 1 ≤ m) (hi : m ≤ N) (test : increases m f (b m) f (b m))
    (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ N) : Growth m n := by
  refine fromBounds (fun e => by omega) hn hu ?_ test
  intro i hi'
  obtain ⟨e,g⟩ := (canonical m).recurs.unique (certified h lo hi) i hi'
  exact ⟨e.ge,e.le,(g _ le_rfl).ge,(g _ le_rfl).le⟩

theorem mixedInc {f b u : ℕ} {g : ℕ → ℕ} (hinf : growth.UnrestrictedRows f b)
    (h : growth.FiniteRows 18 u g) (test : increases 18 u (g 18) f b)
    (m n : ℕ) (hm : 18 ≤ m) (hn : 2 ≤ n) (hu : n ≤ N) : Growth m n := by
  refine fromBounds (fun e => by omega) hn hu ?_ test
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
