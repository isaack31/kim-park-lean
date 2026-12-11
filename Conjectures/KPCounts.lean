import Conjectures.KPDecode
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Multiset.Replicate

/-!
Double counting multisets by the weight and multiplicity of a marked object.
The finite sets are supplied with their membership specifications, so no
choice of ordering, encoding, or enumeration of objects is needed.
-/
namespace KPFinite

open Finset
variable {α : Type*} [DecidableEq α]

namespace Counts

lemma sum_eval (f : ℕ → ℕ) (n : ℕ) :
    evalSum f n = ∑ i ∈ range n, f (i+1) := by
  induction n with
  | zero => simp [evalSum]
  | succ n ih => rw [evalSum, sum_range_succ, ih]

lemma sum_shift (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range (n+1), f i) = f 0 + evalSum f n := by
  rw [sum_range_succ', sum_eval, add_comm]

omit [DecidableEq α] in
lemma flat (s : Multiset α) : (s.map (fun _ => 1 : α → ℕ)).sum = s.card := by simp

omit [DecidableEq α] in
lemma repeat_weight (w : α → ℕ) (x : α) (k : ℕ) (s : Multiset α) :
    ((Multiset.replicate k x + s).map w).sum = w x * k + (s.map w).sum := by
  rw [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
    nsmul_eq_mul, Nat.cast_id, mul_comm k]

lemma count_weight_le (w : α → ℕ) {s : Multiset α} {x : α} {k : ℕ} (h : k ≤ s.count x) :
    w x * k ≤ (s.map w).sum := by
  obtain ⟨t,rfl⟩ := Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp h)
  rw [repeat_weight]
  exact Nat.le_add_right _ _

/-- Deletion of k copies of a specified x is inverse to adding them. -/
lemma erase_card (C R : Finset (Multiset α)) (x : α) (k : ℕ)
    (h : ∀ s, s ∈ R ↔ Multiset.replicate k x + s ∈ C) :
    (C.filter (fun s => k ≤ s.count x)).card = R.card := by
  have eq : C.filter (fun s => k ≤ s.count x) =
      R.image (fun s => Multiset.replicate k x + s) := by
    ext s
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨hs,hk⟩
      obtain ⟨t,rfl⟩ := Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp hk)
      exact ⟨t,(h t).mpr hs,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨(h t).mp ht, Multiset.le_count_iff_replicate_le.mpr
        (Multiset.le_iff_exists_add.mpr ⟨t,rfl⟩)⟩
  rw [eq,card_image_of_injective _ (add_right_injective _)]

/-- The order-k layer counts every distinct x having at least k copies once. -/
def layer (C : Finset (Multiset α)) (A : Finset α) (k : ℕ) :=
  ∑ x ∈ A, (C.filter (fun s => k ≤ s.count x)).card

lemma layer_count (C R : Finset (Multiset α)) (A : Finset α) (k : ℕ)
    (h : ∀ x ∈ A, ∀ s, s ∈ R ↔ Multiset.replicate k x + s ∈ C) :
    layer C A k = A.card * R.card :=
  sum_const_nat (fun x hx => erase_card C R x k (h x hx))

lemma weight_by_type (w : α → ℕ) (A : ℕ → Finset α)
    (ha : ∀ i x, x ∈ A i ↔ w x = i) (h : ℕ → ℕ)
    (s : Multiset α) (n : ℕ) (hs : (s.map w).sum ≤ n) :
    (s.map (fun x => h (w x))).sum =
      ∑ i ∈ range (n+1), ∑ x ∈ A i, h i * s.count x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons] at hs ⊢
    rw [ih (by omega)]
    simp only [Multiset.count_cons, mul_add, mul_ite, mul_one, mul_zero,
      sum_add_distrib, sum_ite_eq']
    simp only [ha, sum_ite_eq, mem_range, show w a < n+1 by omega, if_true]
    exact add_comm _ _

lemma count_layers (c l : ℕ) (h : c ≤ l) :
    c = ∑ k ∈ range l, if k+1 ≤ c then 1 else 0 := by
  induction l, h using Nat.le_induction with
  | base =>
    have hh := sum_const_nat (s := range c) (m := 1)
      (f := fun k => if k+1 ≤ c then 1 else 0) (fun k hk => if_pos (mem_range.mp hk))
    simpa using hh.symm
  | succ l hl ih =>
    rw [sum_range_succ, if_neg (by omega), add_zero]
    exact ih

lemma all_layers (C : Finset (Multiset α)) (A : Finset α) (u l : ℕ)
    (large : ∀ s ∈ C, ∀ x ∈ A, s.count x ≤ l) :
    (∑ s ∈ C, ∑ x ∈ A, u * s.count x) = evalSum (fun k => u * layer C A k) l := by
  rw [sum_eval, sum_comm]
  simp only [layer, mul_sum]
  rw [sum_comm (s := range l)]
  refine sum_congr rfl fun x hx => ?_
  calc
    _ = ∑ s ∈ C, ∑ k ∈ range l, u * (if k+1 ≤ s.count x then 1 else 0) := by
      refine sum_congr rfl fun s hs => ?_
      rw [← mul_sum, ← count_layers _ _ (large s hs x hx)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_sum, sum_boole, Nat.cast_id]

lemma marked (w : α → ℕ) (A : ℕ → Finset α)
    (ha : ∀ i x, x ∈ A i ↔ w x = i)
    (C : Finset (Multiset α)) (n total : ℕ) (h limit : ℕ → ℕ)
    (wt : ∀ s ∈ C, (s.map w).sum = n)
    (cost : ∀ s ∈ C, (s.map (fun x => h (w x))).sum = total)
    (large : ∀ i, ∀ s ∈ C, ∀ x ∈ A i, s.count x ≤ limit i) :
    total * C.card =
      ∑ i ∈ range (n+1), evalSum (fun k => h i * layer C (A i) k) (limit i) := by
  rw [mul_comm total, ← sum_const_nat cost]
  calc
    _ = ∑ s ∈ C, ∑ i ∈ range (n+1), ∑ x ∈ A i, h i * s.count x :=
      sum_congr rfl fun s hs => weight_by_type w A ha h s n (wt s hs).le
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => all_layers C (A i) _ _ (large i)

lemma group_layer (w : α → ℕ) (A : ℕ → Finset α)
    (B : ℕ → ℕ → Finset (Multiset α))
    (ha : ∀ i x, x ∈ A i ↔ w x = i)
    (hb : ∀ j n s, s ∈ B j n ↔ s.card = j ∧ (s.map w).sum = n)
    {i k j n : ℕ} (hk : k ≤ j) (hn : i*k ≤ n) :
    layer (B j n) (A i) k = (A i).card * (B (j-k) (n-i*k)).card := by
  apply layer_count
  intro x hx s
  rw [hb, hb, Multiset.card_add, Multiset.card_replicate, repeat_weight, (ha i x).mp hx]
  omega

lemma group_zero (w : α → ℕ) (A : ℕ → Finset α)
    (B : ℕ → ℕ → Finset (Multiset α))
    (ha : ∀ i x, x ∈ A i ↔ w x = i)
    (hb : ∀ j n s, s ∈ B j n ↔ s.card = j ∧ (s.map w).sum = n)
    {i k j n : ℕ} (hn : n < i*k) : layer (B j n) (A i) k = 0 := by
  apply sum_eq_zero
  intro x hx
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨hb',hk⟩ := mem_filter.mp hs
  have le := count_weight_le w hk
  rw [(ha i x).mp hx, ((hb j n s).mp hb').2] at le
  exact hn.not_ge le

lemma weight_limit (w : α → ℕ) {s : Multiset α} {x : α} {i n : ℕ}
    (hi : 1 ≤ i) (hx : w x = i) (hn : (s.map w).sum = n) : s.count x ≤ n / i := by
  rw [Nat.le_div_iff_mul_le hi, mul_comm, ← hx, ← hn]
  exact count_weight_le w le_rfl

lemma weight_marked (w : α → ℕ) (A : ℕ → Finset α)
    (ha : ∀ i x, x ∈ A i ↔ w x = i)
    (C : Finset (Multiset α)) (n : ℕ) (limit : ℕ → ℕ)
    (wt : ∀ s ∈ C, (s.map w).sum = n)
    (large : ∀ i, ∀ s ∈ C, ∀ x ∈ A i, s.count x ≤ limit i) :
    n * C.card =
      evalSum (fun i => evalSum (fun k => i * layer C (A i) k) (limit i)) n := by
  rw [marked w A ha C n n id limit wt wt large, sum_shift]
  simp [sum_eval]

end Counts
open Counts

/-- Count a marked occurrence among j objects, first by the number of copies
needed to reach it, then by the object's weight (including zero). -/
theorem count_groups (w : α → ℕ) (A : ℕ → Finset α)
    (B : ℕ → ℕ → Finset (Multiset α))
    (ha : ∀ i x, x ∈ A i ↔ w x = i)
    (hb : ∀ j n s, s ∈ B j n ↔ s.card = j ∧ (s.map w).sum = n)
    (j n : ℕ) :
    j * (B j n).card =
      groupTerm (fun i => (A i).card) (fun r t => (B r t).card) j n := by
  have sizes : ∀ s ∈ B j n, s.card = j := fun s hs => ((hb j n s).mp hs).1
  have wt : ∀ s ∈ B j n, (s.map w).sum = n := fun s hs => ((hb j n s).mp hs).2
  have large : ∀ i, ∀ s ∈ B j n, ∀ x ∈ A i, s.count x ≤ j :=
    fun _ s hs x _ => (Multiset.count_le_card x s).trans (sizes s hs).le
  rw [marked w A ha (B j n) n j (fun _ => 1) (fun _ => j) wt
    (fun s hs => (flat s).trans (sizes s hs)) large]
  simp only [groupTerm, sum_eval, one_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  have hk : l+1 ≤ j := mem_range.mp hl
  have pos : 0 < l+1 := Nat.succ_pos _
  let f := fun i => layer (B j n) (A i) (l+1)
  have short : (∑ i ∈ range (n+1), f i) = ∑ i ∈ range (n/(l+1)+1), f i := by
    symm
    apply sum_subset (range_mono (Nat.succ_le_succ (Nat.div_le_self _ _)))
    intro i _ hi
    have h : ¬ i ≤ n/(l+1) := fun le => hi (mem_range.mpr (Nat.lt_succ_of_le le))
    exact group_zero w A B ha hb (lt_of_not_ge (fun h' => h ((Nat.le_div_iff_mul_le pos).mpr h')))
  rw [short]
  have reindex : (∑ i ∈ range (n/(l+1)+1), f i) =
      ∑ i ∈ range (n/(l+1)+1), (A i).card * (B (j-(l+1)) (n-i*(l+1))).card := by
    apply sum_congr rfl
    intro i hi
    exact group_layer w A B ha hb hk ((Nat.le_div_iff_mul_le pos).mp
      (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [reindex, sum_shift, sum_eval, zero_mul, Nat.sub_zero]

/-- Count the total weight of a multiset of prescribed cardinality. -/
theorem count_weight_groups (w : α → ℕ) (A : ℕ → Finset α)
    (B : ℕ → ℕ → Finset (Multiset α))
    (ha : ∀ i x, x ∈ A i ↔ w x = i)
    (hb : ∀ j n s, s ∈ B j n ↔ s.card = j ∧ (s.map w).sum = n)
    (j n : ℕ) :
    n * (B j n).card = evalSum (fun i =>
      evalSum (fun k => i * (A i).card * (B (j-k) (n-i*k)).card) (min j (n/i))) n := by
  let limit := fun i => if i = 0 then j else min j (n/i)
  have wt : ∀ s ∈ B j n, (s.map w).sum = n := fun s hs => ((hb j n s).mp hs).2
  have large : ∀ i, ∀ s ∈ B j n, ∀ x ∈ A i, s.count x ≤ limit i := by
    intro i s hs x hx
    have le := (Multiset.count_le_card x s).trans ((hb j n s).mp hs).1.le
    unfold limit
    split
    · exact le
    · exact le_min le (weight_limit w (by omega) ((ha i x).mp hx) (wt s hs))
  rw [weight_marked w A ha _ n limit wt large]
  apply Decode.sum_eq
  intro i hi _
  rw [show limit i = min j (n/i) by simp [limit, show i ≠ 0 by omega]]
  apply Decode.sum_eq
  intro k _ hk
  obtain ⟨hkj,hkn⟩ := le_min_iff.mp hk
  have hki := (Nat.le_div_iff_mul_le hi).mp hkn
  rw [mul_comm k i] at hki
  rw [group_layer w A B ha hb hkj hki, mul_assoc]

/-- Count total weight with no cardinality constraint and strictly positive weights. -/
theorem count_msets (w : α → ℕ) (A : ℕ → Finset α)
    (B : ℕ → Finset (Multiset α))
    (ha : ∀ i x, x ∈ A i ↔ w x = i)
    (hb : ∀ n s, s ∈ B n ↔ (s.map w).sum = n)
    (pos : ∀ x, 0 < w x) (n : ℕ) :
    n * (B n).card = msetTerm (fun i => (A i).card) (fun i => (B i).card) n := by
  have wt : ∀ s ∈ B n, (s.map w).sum = n := fun s hs => (hb n s).mp hs
  have large : ∀ i, ∀ s ∈ B n, ∀ x ∈ A i, s.count x ≤ n/i := by
    intro i s hs x hx
    have eq := (ha i x).mp hx
    exact weight_limit w (eq ▸ pos x) eq (wt s hs)
  rw [weight_marked w A ha _ n (fun i => n/i) wt large]
  apply Decode.sum_eq
  intro i hi _
  apply Decode.sum_eq
  intro k _ hk
  have hki := (Nat.le_div_iff_mul_le hi).mp hk
  rw [mul_comm k i] at hki
  rw [mul_assoc]
  apply congrArg (i * ·)
  apply layer_count
  intro x hx s
  rw [hb, hb, repeat_weight, (ha i x).mp hx]
  omega

end KPFinite
