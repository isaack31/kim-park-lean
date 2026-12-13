import Mathlib.Data.Real.Basic
import KPGrowthWide
import Conjectures.KPStable

/-! Connect the packed finite certificates to the actual quotient cardinalities. -/
namespace KPGrowthWide
open KimPark KimPark.Sharp
open KPFinite (msetTerm groupTerm checks_spec evalSum)
open KPLower (Seq)

/-- Newton's identities for groups (including the empty forest)
and the logarithmic derivative for multisets of trees. -/
structure Prefix (m : ℕ) (F : Seq) (B : ℕ → Seq) : Prop where
  start : F 0 = 1
  empty : ∀ n, B 0 n = if n = 0 then 1 else 0
  forest : ∀ n, n ≤ N → n * F n = msetTerm (fun i => B m (i-1)) F n
  group : ∀ j n, 1 ≤ j → j ≤ m → n ≤ N → j * B j n = groupTerm F B j n

structure Unlimited (F B : Seq) : Prop where
  start : F 0 = 1
  empty : B 0 = 1
  forest : ∀ n, n ≤ N → n * F n = msetTerm (fun i => B (i-1)) F n
  groups : ∀ n, n ≤ N → n * B n = msetTerm F B n

private lemma sum_eq {f g : Seq} (n : ℕ) (h : ∀ i, 1 ≤ i → i ≤ n → f i = g i) :
    evalSum f n = evalSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evalSum, evalSum, ih (fun i hi hi' => h i hi (by omega)), h (n+1) (by omega) le_rfl]

private theorem mset_eq {v w v' w' : Seq} {n : ℕ}
    (hw : ∀ i, 1 ≤ i → i ≤ n → w i = w' i)
    (hv : ∀ i, i < n → v i = v' i) :
    msetTerm w v n = msetTerm w' v' n := by
  apply sum_eq
  intro i hi hin
  apply sum_eq
  intro k hk _
  have : 0 < i*k := Nat.mul_pos hi hk
  rw [hw i hi hin, hv _ (by omega)]

theorem Prefix.unique {m : ℕ} {F G : Seq} {B C : ℕ → Seq}
    (h : Prefix m F B) (g : Prefix m G C) (n : ℕ) (hn : n ≤ N) :
    F n = G n ∧ ∀ j, j ≤ m → B j n = C j n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have fg : F n = G n := by
      by_cases z : n = 0
      · rw [z, h.start, g.start]
      apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
      rw [h.forest n hn, g.forest n hn]
      apply mset_eq
      · intro i hi hin
        exact (ih (i-1) (by omega) (by omega)).2 m le_rfl
      · exact fun i hi => (ih i hi (by omega)).1
    have same (i) (hi : i ≤ n) : F i = G i := by
      rcases hi.eq_or_lt with rfl | lt
      · exact fg
      · exact (ih i lt (by omega)).1
    refine ⟨fg,?_⟩
    intro j
    induction j using Nat.strong_induction_on with
    | h j prev =>
      intro hj
      by_cases z : j = 0
      · rw [z, h.empty, g.empty]
      apply Nat.eq_of_mul_eq_mul_left (show 0 < j by omega)
      rw [h.group j n (by omega) hj hn, g.group j n (by omega) hj hn]
      apply sum_eq
      intro k hk _
      rw [same 0 (by omega), prev (j-k) (by omega) (by omega)]
      congr 1
      apply sum_eq
      intro i hi hik
      have prod := Nat.mul_pos hi hk
      have hin := hik.trans (Nat.div_le_self n k)
      rw [same i (hik.trans (Nat.div_le_self _ _)),
          (ih (n-i*k) (by omega) (by omega)).2 (j-k) (by omega)]

theorem Unlimited.unique {F G B C : Seq}
    (h : Unlimited F B) (g : Unlimited G C) (n : ℕ) (hn : n ≤ N) :
    F n = G n ∧ B n = C n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · simp [z, h.start, g.start, h.empty, g.empty]
    have pos : 0 < n := by omega
    have fg : F n = G n := by
      apply Nat.eq_of_mul_eq_mul_left pos
      rw [h.forest n hn, g.forest n hn]
      apply mset_eq
      · intro i hi hin
        exact (ih (i-1) (by omega) (by omega)).2
      · exact fun i hi => (ih i hi (by omega)).1
    refine ⟨fg, Nat.eq_of_mul_eq_mul_left pos ?_⟩
    rw [h.groups n hn, g.groups n hn]
    apply mset_eq
    · intro i _ hi
      rcases hi.eq_or_lt with rfl | lt
      · exact fg
      · exact (ih i lt (by omega)).1
    · exact fun i hi => (ih i hi (by omega)).2

theorem certified {m f : ℕ} {b : ℕ → ℕ} (h : FiniteRows m f b)
    (lo : 1 ≤ m) (hi : m ≤ 18) :
    Prefix m (coeff f) (fun j => coeff (b j)) := by
  refine ⟨small_zero h.1, ?_, fun _ hn => h.forest lo hn,
    fun _ _ hj hm hn => h.group hi hj hm hn⟩
  intro n
  rw [h.2.2.1]
  cases n with
  | zero => decide +kernel
  | succ n =>
    have lt : 1 < Decode.X ^ (n+1) :=
      one_lt_pow₀ (by decide +kernel : 1 < Decode.X) (by omega)
    rw [Decode.coeff_eq, Nat.div_eq_of_lt lt]
    simp

theorem actual (m : ℕ) : Prefix m (F m) (B m) := by
  refine ⟨(canonical m).f0,(canonical m).emptyB,?_,fun j n _ _ _ => (canonical m).groupB j n⟩
  intro n _
  unfold F B
  rw [Species.weightF]
  apply Decode.sum_eq
  intro i hi _
  cases i with
  | zero => omega
  | succ i => rfl

theorem actualInf : Unlimited forest groups :=
  ⟨(canonical 0).f0,(canonical 0).b0 0, fun n _ => forest_eq n, fun n _ => groups_eq n⟩

theorem decodeInf {f b : ℕ} (h : UnrestrictedRows f b) (n : ℕ) (hn : n ≤ N) :
    forest n = coeff f n ∧ groups n = coeff b n :=
  actualInf.unique ⟨small_zero h.1, small_zero h.2.2.1, fun _ hi => h.forest hi,
    fun _ hi => h.groups hi⟩ n hn

private theorem ratio_eq (m j : ℕ) :
    (KimPark.ratio m (j+1) : ℝ) = (B m m j : ℝ) / F m j := by
  simp only [ratio, treeCard, forestCard, Species.tree, KPLower.Z, Nat.add_sub_cancel,
    B, F, Rat.cast_div, Rat.cast_natCast]

def Bounds (m f b u c n : ℕ) : Prop :=
  coeff f n ≤ F m n ∧ F m n ≤ coeff u n ∧
  coeff b n ≤ B m m n ∧ B m m n ≤ coeff c n

private theorem quotient {m f b u c j : ℕ} (h : Bounds m f b u c j)
    (pos : 0 < coeff f j) :
    (coeff b j : ℝ) / coeff u j ≤ (KimPark.ratio m (j+1) : ℝ) ∧
    (KimPark.ratio m (j+1) : ℝ) ≤ (coeff c j : ℝ) / coeff f j := by
  rw [ratio_eq]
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
    (bounds : ∀ i ≤ N, Bounds m f b u c i) (test : increases f b u c = true) :
    Growth m n := by
  have check := checks_spec test (n-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at check
  unfold stepOK at check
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

theorem finiteInc {m f : ℕ} {b : ℕ → ℕ} (h : FiniteRows m f b)
    (lo : 1 ≤ m) (hi : m ≤ 18) (test : increases f (b m) f (b m) = true)
    (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ N) : Growth m n := by
  refine fromBounds hn hu ?_ test
  intro i hi'
  obtain ⟨e,g⟩ := (actual m).unique (certified h lo hi) i hi'
  exact ⟨e.ge,e.le,(g _ le_rfl).ge,(g _ le_rfl).le⟩

theorem mixedInc {f b u : ℕ} {g : ℕ → ℕ} (hinf : UnrestrictedRows f b)
    (h : FiniteRows 18 u g) (test : increases u (g 18) f b = true)
    (m n : ℕ) (hm : 18 ≤ m) (hn : 2 ≤ n) (hu : n ≤ N) : Growth m n := by
  refine fromBounds hn hu ?_ test
  intro i hi
  have large := mono (Nat.le_max_left m i) i
  have e := diagonal (max m i) i (Nat.le_max_right m i)
  have inf := decodeInf hinf i hi
  rw [e.1,e.2,inf.1,inf.2] at large
  have small := mono hm i
  have p := (actual 18).unique (certified h (by decide) le_rfl) i hi
  rw [p.1,p.2 18 le_rfl] at small
  exact ⟨small.1,large.1,small.2,large.2⟩

end KPGrowthWide
