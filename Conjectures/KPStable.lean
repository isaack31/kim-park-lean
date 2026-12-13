import Conjectures.KPComplete

/-! Stabilization of the quotient counts, without introducing an infinite colour type.
The diagonal palette already realizes the unrestricted coefficient at each order. -/
noncomputable section
namespace KimPark.Sharp
open KPLower KPFinite

def F (m : ℕ) := (canonical m).F
def B (m : ℕ) := (canonical m).B
def forest (n : ℕ) := F n n
def groups (n : ℕ) := B n n n

theorem mono {m r : ℕ} (hm : m ≤ r) (n : ℕ) :
    F m n ≤ F r n ∧ B m m n ≤ B r r n := by
  have h := capacity_mono (f := F) (B := B) (fun k => (canonical k).weightF)
    (fun k => (canonical k).weightB) (fun k => (canonical k).f0)
    (fun k => (canonical k).b0) hm n
  exact ⟨h.1, h.2 m r hm⟩

theorem stable (n m r : ℕ) (hm : n ≤ m) (hr : n ≤ r) :
    F m n = F r n ∧ ∀ j k, n ≤ j → n ≤ k → B m j n = B r k n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      simp only [F, B, Species.f0, Species.b0, implies_true, and_self]
    have pos : 0 < n := by omega
    have fg : F m n = F r n := by
      apply Nat.eq_of_mul_eq_mul_left pos
      unfold F
      rw [Species.weightF, Species.weightF]
      apply Decode.sum_eq
      intro i hi hin
      apply Decode.sum_eq
      intro k hk _
      have hprod := Nat.mul_pos hi hk
      have h1 : Z ((canonical m).B m) i = Z ((canonical r).B r) i := by
        cases i with
        | zero => omega
        | succ i => exact (ih i (by omega) (by omega) (by omega)).2 m r (by omega) (by omega)
      rw [h1]
      exact congrArg (_ * ·) (ih (n-i*k) (by omega) (by omega) (by omega)).1
    refine ⟨fg, ?_⟩
    intro j k hj hk
    apply Nat.eq_of_mul_eq_mul_left pos
    unfold B
    rw [Species.weightB, Species.weightB]
    apply Decode.sum_eq
    intro i hi hin
    rw [min_eq_right ((Nat.div_le_self n i).trans hj),
        min_eq_right ((Nat.div_le_self n i).trans hk)]
    apply Decode.sum_eq
    intro a ha han
    have hp : a ≤ i*a := Nat.le_mul_of_pos_left a hi
    have fi : (canonical m).F i = (canonical r).F i := by
      rcases hin.eq_or_lt with rfl | lt
      · exact fg
      · exact (ih i lt (by omega) (by omega)).1
    rw [fi]
    exact congrArg (_ * ·) ((ih (n-i*a) (by omega) (by omega) (by omega)).2
      (j-a) (k-a) (by omega) (by omega))

theorem diagonal (m n : ℕ) (h : n ≤ m) :
    F m n = forest n ∧ B m m n = groups n :=
  ⟨(stable n m n h le_rfl).1, (stable n m n h le_rfl).2 m n h le_rfl⟩

theorem forest_eq (n : ℕ) :
    n * forest n = msetTerm (fun i => groups (i-1)) forest n := by
  change n * (canonical n).F n = _
  rw [Species.weightF]
  apply Decode.sum_eq
  intro i hi hin
  apply Decode.sum_eq
  intro k hk _
  have g : Z ((canonical n).B n) i = groups (i-1) := by
    cases i with
    | zero => omega
    | succ i => exact (diagonal n i (by omega)).2
  rw [g]
  exact congrArg (_ * ·) (diagonal n (n-i*k) (by omega)).1

theorem groups_eq (n : ℕ) :
    n * groups n = msetTerm forest groups n := by
  change n * (canonical n).B n n = _
  rw [Species.weightB]
  apply Decode.sum_eq
  intro i hi hin
  rw [min_eq_right (Nat.div_le_self n i)]
  apply Decode.sum_eq
  intro k hk _
  have f : (canonical n).F i = forest i := (diagonal n i hin).1
  have hp := Nat.le_mul_of_pos_left k hi
  rw [f]
  exact congrArg (_ * ·) ((stable (n-i*k) n (n-i*k) (by omega) le_rfl).2
    (n-k) (n-i*k) (by omega) le_rfl)

theorem unrestricted {L : ℕ} : Unbounded forest groups L :=
  ⟨(canonical 0).f0,(canonical 0).b0 0,fun j _ => forest_eq j, fun j _ => groups_eq j⟩

end KimPark.Sharp
