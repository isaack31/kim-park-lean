import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Multiset.Filter

/-! Marking the smallest root group of a smallest component works uniformly
for trees and disconnected forests. Filtering the marked group recovers
every added component, even if some of them are repeated. -/
namespace KPMark
open Multiset

def wt {α : Type} (w : α → ℕ) (s : Multiset α) := (s.map w).sum

variable {α : Type}

@[simp] theorem wt_zero (w : α → ℕ) : wt w 0 = 0 := by simp [wt]

@[simp] theorem wt_cons (w : α → ℕ) (a : α) (r : Multiset α) :
    wt w (a ::ₘ r) = w a + wt w r := by simp [wt]

@[simp] theorem wt_add (w : α → ℕ) (r s : Multiset α) :
    wt w (r + s) = wt w r + wt w s := by simp [wt]

theorem le_wt (w : α → ℕ) {a : α} {r : Multiset α} (ha : a ∈ r) : w a ≤ wt w r := by
  classical
  conv => rhs; rw [← cons_erase ha, wt_cons]
  exact Nat.le_add_right _ _

variable {m : ℕ} (hm : 2 ≤ m)
    (w : α → ℕ) (root : α → Multiset (Multiset α))
    (inj : Function.Injective root) (rc : ∀ a, (root a).card = m)
    (rw : ∀ a, w a = wt (wt w) (root a) + 1)

private def Enc (s : Multiset α) (P : Multiset α × Multiset (Multiset α)) : Prop :=
  ∃ (a : α) (r b : Multiset α) (c : Multiset (Multiset α)),
    s = a ::ₘ r ∧ root a = b ::ₘ c ∧ P = (b+r,c) ∧
    (∀ x ∈ r, w a ≤ w x) ∧ (∀ t ∈ c, wt w b ≤ wt w t)

include hm rc in
private theorem encode (s : {s : Multiset α // s ≠ 0}) :
    ∃ P, Enc w root s.val P := by
  classical
  obtain ⟨a,ha,ma⟩ := exists_min_image w s.property
  have hp : (root a) ≠ 0 := card_pos.mp (by rw [rc]; omega)
  obtain ⟨b,hb,mb⟩ := exists_min_image (wt w) hp
  exact ⟨(b+s.val.erase a,(root a).erase b),a,s.val.erase a,b,(root a).erase b,
    (cons_erase ha).symm,(cons_erase hb).symm,rfl,
    fun x hx => ma x (mem_of_mem_erase hx), fun t ht => mb t (mem_of_mem_erase ht)⟩

private def large (c : Multiset (Multiset α)) (x : α) : Prop := ∀ t ∈ c, wt w t < w x

include hm rc rw in
private theorem recover {a : α} {r b : Multiset α} {c : Multiset (Multiset α)}
    (hr : root a = b ::ₘ c) (ma : ∀ x ∈ r, w a ≤ w x) (mb : ∀ t ∈ c, wt w b ≤ wt w t)
    [DecidablePred (large w c)] : (b+r).filter (large w c) = r := by
  have hc := rc a
  rw [hr, card_cons] at hc
  obtain ⟨u,hu⟩ := exists_mem_of_ne_zero (show c ≠ 0 from card_pos.mp (by omega))
  have small : b.filter (large w c) = 0 := by
    refine filter_eq_nil.mpr ?_
    intro x hx h
    exact (h u hu).not_ge ((le_wt w hx).trans (mb u hu))
  have big : r.filter (large w c) = r := by
    refine filter_eq_self.mpr ?_
    intro x hx t ht
    have le := le_wt (wt w) (mem_cons.mpr (Or.inr ht) : t ∈ b ::ₘ c)
    have h := rw a
    rw [hr] at h
    have := ma x hx
    omega
  rw [filter_add, small, big, zero_add]

include hm rc rw inj in
private theorem unique_input {s s' : Multiset α} {P : Multiset α × Multiset (Multiset α)}
    (e : Enc w root s P) (e' : Enc w root s' P) : s = s' := by
  classical
  obtain ⟨a,r,b,c,rfl,hr,rfl,ma,mb⟩ := e
  obtain ⟨d,u,v,j,rfl,hd,h,md,mv⟩ := e'
  obtain ⟨eq,hc⟩ := Prod.mk.inj h
  subst j
  have rr := recover hm w root rc rw hr ma mb
  have uu := recover hm w root rc rw hd md mv
  rw [eq,uu] at rr
  subst u
  have bv := add_right_cancel eq
  subst v
  have ad := inj (hr.trans hd.symm)
  rw [ad]

include hm rc rw inj in
theorem marking :
    ∃ Φ : {s : Multiset α // s ≠ 0} → Multiset α × Multiset (Multiset α),
      Function.Injective Φ ∧ ∀ s,
        (Φ s).2.card = m-1 ∧
        wt w s.val = wt w (Φ s).1 + wt (wt w) (Φ s).2 + 1 ∧
        ((∀ t ∈ (Φ s).2, wt w (Φ s).1 ≤ wt w t) ∨
         (∀ t ∈ (Φ s).2, wt w t < wt w (Φ s).1)) := by
  classical
  let Φ := fun s => (encode hm w root rc s).choose
  have spec : ∀ s, Enc w root s.val (Φ s) := fun s => (encode hm w root rc s).choose_spec
  refine ⟨Φ, ?_, ?_⟩
  · intro s t eq
    exact Subtype.ext (unique_input hm w root inj rc rw (spec s) (eq.symm ▸ spec t))
  intro s
  obtain ⟨a,r,b,c,hs,hr,hp,ma,mb⟩ := spec s
  rw [hs,hp]
  have hc := rc a
  have h := rw a
  rw [hr, card_cons] at hc
  rw [hr, wt_cons] at h
  simp only [wt_cons,wt_add]
  refine ⟨by omega,by omega,?_⟩
  by_cases he : r = 0
  · left
    simpa [he] using mb
  right
  obtain ⟨x,hx⟩ := exists_mem_of_ne_zero he
  intro t ht
  have := le_wt (wt w) ht
  have := ma x hx
  have := le_wt w hx
  omega

end KPMark
