import Conjectures.KPGrades

/-! The two disjoint families of root markings, counted by weight.
A singleton mark may tie the largest group at order three. -/
noncomputable section
namespace KimPark.Species
open KPMark KPLower Finset
open scoped Classical
variable {m : ℕ} (S : Species m)

private def targets (n : ℕ) : Finset (S.Forest × S.Groups) :=
  (range (n+1)).biUnion fun j => S.forests j ×ˢ S.groups (m-1) (n-j)

private theorem in_targets {n : ℕ} {p : S.Forest × S.Groups}
    (size : p.2.card = m-1) (weight : wt S.w p.1 + wt (wt S.w) p.2 = n) :
    p ∈ S.targets n := by
  refine mem_biUnion.mpr ⟨wt S.w p.1,mem_range.mpr (by omega),
    mem_product.mpr ⟨(S.mem_forests ..).mpr rfl,?_⟩⟩
  exact (mem_fixed ..).mpr ⟨size,by omega⟩

private theorem target_bound (n : ℕ) :
    (S.targets n).card ≤ C S.F (S.B (m-1)) n := by
  unfold targets
  refine card_biUnion_le.trans ?_
  simp only [card_product]
  exact le_rfl

private def outside (p : S.Forest × S.Groups) : Prop :=
  (∀ t ∈ p.2, wt S.w p.1 ≤ wt S.w t) ∨ (∀ t ∈ p.2, wt S.w t < wt S.w p.1)

private theorem ordinary_markings (hm : 3 ≤ m) (n : ℕ) :
    S.F (n+1) ≤ ((S.targets n).filter S.outside).card := by
  obtain ⟨Φ,inj,spec⟩ := marking (show 2 ≤ m by omega) S.w S.root S.inj S.rc S.rw
  have ne : ∀ s ∈ S.forests (n+1), s ≠ 0 := by
    intro s hs h
    rw [S.mem_forests,h,wt_zero] at hs
    omega
  let src : {s // s ∈ S.forests (n+1)} → {s : S.Forest // s ≠ 0} :=
    fun s => ⟨s.val,ne _ s.property⟩
  have image : ∀ s, Φ (src s) ∈ (S.targets n).filter S.outside := by
    intro s
    obtain ⟨size,weight,position⟩ := spec (src s)
    have eq : wt S.w (src s).val = n+1 := (S.mem_forests ..).mp s.property
    exact mem_filter.mpr ⟨S.in_targets size (by omega),position⟩
  apply card_le_card_of_injective (f := fun s => ⟨Φ (src s),image s⟩)
  intro s t eq
  have h := congrArg Subtype.val (inj (congrArg Subtype.val eq))
  exact Subtype.ext h

private theorem extra_markings (hm : 3 ≤ m) (leaf : ∃ a : S.Tree, S.w a = 1)
    (n : ℕ) (hn : 3 ≤ n+1) :
    S.F (n+1-2) ≤ ((S.targets n).filter (fun p => ¬ S.outside p)).card := by
  obtain ⟨a,ha⟩ := leaf
  let mark : S.Forest := a ::ₘ 0
  let pad : S.Groups := Multiset.replicate (m-2) 0
  have mark_w : wt S.w mark = 1 := by unfold mark; rw [wt_cons,wt_zero,ha]
  have pad_w : wt (wt S.w) pad = 0 := by
    have h : ∀ j, wt (wt S.w) (Multiset.replicate j (0 : S.Forest)) = 0 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [Multiset.replicate_succ,wt_cons,wt_zero,ih,zero_add]
    exact h _
  have pad_0 : (0 : S.Forest) ∈ pad := Multiset.mem_replicate.mpr ⟨by omega,rfl⟩
  let f : S.Forest → S.Forest × S.Groups := fun s => (mark, s ::ₘ pad)
  apply card_le_card_of_injOn f
  · intro s hs
    have ws := (S.mem_forests ..).mp hs
    refine mem_filter.mpr ⟨S.in_targets ?_ ?_, ?_⟩
    · change (s ::ₘ pad).card = m-1
      rw [Multiset.card_cons,show pad.card = m-2 from Multiset.card_replicate ..]
      omega
    · change wt S.w mark + wt (wt S.w) (s ::ₘ pad) = n
      rw [mark_w,wt_cons,pad_w,ws]
      omega
    · rintro (small|big)
      · have h : wt S.w mark ≤ wt S.w 0 := small 0 (Multiset.mem_cons_of_mem pad_0)
        rw [wt_zero,mark_w] at h
        omega
      · have h : wt S.w s < wt S.w mark := big s (Multiset.mem_cons_self s pad)
        omega
  · intro s _ t _ eq
    exact (Multiset.cons_inj_left pad).mp (congrArg Prod.snd eq)

theorem marked (hm : 3 ≤ m) (leaf : ∃ a : S.Tree, S.w a = 1) (i : ℕ) :
    X S.F i + (if 3 ≤ i then S.F (i-2) else 0) ≤ Z (C S.F (S.B (m-1))) i := by
  cases i with
  | zero => simp [X,Z]
  | succ n =>
    change S.F (n+1) + (if 3 ≤ n+1 then S.F (n+1-2) else 0) ≤ C S.F (S.B (m-1)) n
    let A := (S.targets n).filter S.outside
    let B := (S.targets n).filter (fun p => ¬ S.outside p)
    have dis : Disjoint A B := disjoint_left.mpr fun _ l r =>
      (mem_filter.mp r).2 (mem_filter.mp l).2
    have sub : A ∪ B ⊆ S.targets n := union_subset (filter_subset _ _) (filter_subset _ _)
    have extra : (if 3 ≤ n+1 then S.F (n+1-2) else 0) ≤ B.card := by
      split
      · exact S.extra_markings hm leaf n ‹_›
      · exact Nat.zero_le _
    refine (Nat.add_le_add (S.ordinary_markings hm n) extra).trans ?_
    change A.card + B.card ≤ _
    rw [← card_union_of_disjoint dis]
    exact (card_le_card sub).trans (S.target_bound n)

end KimPark.Species
