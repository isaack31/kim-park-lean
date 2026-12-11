import Conjectures.KPRecurrences

/-! Monotonicity in the number of colours and comparison with
the unrestricted model, by strong induction on the vertex count. -/
namespace KimPark
open KPLower KPFinite

namespace Compare

private theorem sum_le {a b : Seq} {r s : ℕ} (hrs : r ≤ s)
    (h : ∀ i, 1 ≤ i → i ≤ r → a i ≤ b i) :
    evalSum a r ≤ evalSum b s := by
  have same : evalSum a r ≤ evalSum b r := by
    induction r with
    | zero => exact le_rfl
    | succ r ih =>
      rw [evalSum, evalSum]
      exact Nat.add_le_add (ih (by omega) (fun i hi hi' => h i hi (by omega)))
        (h (r+1) (by omega) le_rfl)
  apply le_trans same
  clear h same
  induction s, hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs ih => rw [evalSum]; exact le_trans ih (Nat.le_add_right _ _)

/-- The weighted group recurrence. -/
def groups (F : Seq) (B : ℕ → Seq) (j n : ℕ) :=
  evalSum (fun i => evalSum (fun k => i * F i * B (j-k) (n-i*k))
    (min j (n/i))) n

private lemma tree_shift (v : Seq) (i : ℕ) (hi : 1 ≤ i) :
    Z v i = v (i-1) := by
  cases i with
  | zero => omega
  | succ i => rfl

private theorem mset_le {w v w' v' : Seq} {n : ℕ}
    (hw : ∀ i, 1 ≤ i → i ≤ n → w i ≤ w' i)
    (hv : ∀ i, i < n → v i ≤ v' i) :
    msetTerm w v n ≤ msetTerm w' v' n := by
  apply sum_le le_rfl
  intro i hi hin
  apply sum_le le_rfl
  intro k hk _
  have : 0 < i*k := Nat.mul_pos hi hk
  exact Nat.mul_le_mul (Nat.mul_le_mul_left i (hw i hi hin)) (hv (n-i*k) (by omega))

/-- A common induction for finite and unrestricted targets. In the latter
case G j = v for every j, so its weighted recurrence is a supersolution. -/
theorem dominate {F g : Seq} {B G : ℕ → Seq} {m r L : ℕ} (hm : m ≤ r)
    (hf : ∀ n, n * F n = msetTerm (Z (B m)) F n)
    (hb : ∀ j n, n * B j n = groups F B j n)
    (f0 : F 0 = 1) (b0 : ∀ j, B j 0 = 1)
    (hg : ∀ n, n ≤ L → msetTerm (Z (G r)) g n ≤ n * g n)
    (hG : ∀ j n, n ≤ L → groups g G j n ≤ n * G j n)
    (g0 : g 0 = 1) (G0 : ∀ j, G j 0 = 1)
    (n : ℕ) (hn : n ≤ L) :
    F n ≤ g n ∧ ∀ j k, j ≤ k → B j n ≤ G k n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · simp [h, f0, b0, g0, G0]
    have hn' : 0 < n := by omega
    have fg : F n ≤ g n := by
      apply Nat.le_of_mul_le_mul_left _ hn'
      rw [hf]
      apply le_trans _ (hg n hn)
      apply mset_le
      · intro i hi hin
        rw [tree_shift _ i hi, tree_shift _ i hi]
        exact (ih (i-1) (by omega) (by omega)).2 m r hm
      · intro i hi
        exact (ih i hi (by omega)).1
    have upto (i : ℕ) (hi : i ≤ n) : F i ≤ g i := by
      rcases hi.eq_or_lt with rfl | lt
      · exact fg
      · exact (ih i lt (by omega)).1
    refine ⟨fg, ?_⟩
    intro j k hjk
    apply Nat.le_of_mul_le_mul_left _ hn'
    rw [hb]
    apply le_trans _ (hG k n hn)
    unfold groups
    apply sum_le le_rfl
    intro i hi hin
    apply sum_le (min_le_min_right _ hjk)
    intro a ha _
    have pos : 0 < i*a := Nat.mul_pos hi ha
    exact Nat.mul_le_mul (Nat.mul_le_mul_left i (upto i hin))
      ((ih (n-i*a) (by omega) (by omega)).2 (j-a) (k-a) (by omega))

end Compare

variable {f : ℕ → Seq} {B : ℕ → ℕ → Seq}
    (hf : ∀ m n, n * f m n = msetTerm (Z (B m m)) (f m) n)
    (hb : ∀ m j n, n * B m j n =
      evalSum (fun i => evalSum (fun k => i * f m i * B m (j-k) (n-i*k))
        (min j (n/i))) n)
    (f0 : ∀ m, f m 0 = 1) (b0 : ∀ m j, B m j 0 = 1)

include hf hb f0 b0

/-- Enlarging both the local colour bound and the group capacity. -/
theorem capacity_mono {m r : ℕ} (hm : m ≤ r) (n : ℕ) :
    f m n ≤ f r n ∧ ∀ j k, j ≤ k → B m j n ≤ B r k n :=
  Compare.dominate (L := n) (G := B r) (g := f r) hm
    (hf m) (hb m) (f0 m) (b0 m)
    (fun i _ => (hf r i).symm.le) (fun j i _ => (hb r j i).symm.le)
    (f0 r) (b0 r) n le_rfl

/-- In particular, monotonicity within a model holds at all indices. -/
theorem slots_mono (m j k : ℕ) (hjk : j ≤ k) (n : ℕ) :
    B m j n ≤ B m k n :=
  (capacity_mono hf hb f0 b0 (le_refl m) n).2 j k hjk

theorem compare_five (m : ℕ) (hm : 5 ≤ m) (n : ℕ) :
    B 5 5 n ≤ B m m n :=
  (capacity_mono hf hb f0 b0 hm n).2 5 m hm

/-- The unrestricted identities are only required up to N. -/
theorem compare_unbounded {u v : Seq} (inf : Unbounded u v)
    (m n : ℕ) (hn : n ≤ N) : f m n ≤ u n := by
  refine (Compare.dominate (G := fun _ => v) (g := u) (le_refl m)
    (hf m) (hb m) (f0 m) (b0 m) ?_ ?_ inf.start (fun _ => inf.empty) n hn).1
  · intro i hi
    rw [inf.forest i hi]
    apply Compare.mset_le
    · intro j hj _
      exact (Compare.tree_shift v j hj).le
    · exact fun _ _ => le_rfl
  · intro j i hi
    rw [inf.groups i hi]
    unfold Compare.groups msetTerm
    apply Compare.sum_le le_rfl
    intro a _ _
    apply Compare.sum_le (min_le_right _ _)
    exact fun _ _ _ => le_rfl

end KimPark
