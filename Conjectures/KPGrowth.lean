import Conjectures.KPGrades

/-! Forest growth by two disjoint counts. For trees, the number of empty groups
distinguishes the three images. For disconnected forests, the two insertions
overlap only on forests containing both distinguished components. -/
noncomputable section
namespace KimPark.Species
open KPLower KPMark Finset
open scoped Classical
variable {m : ℕ} (S : Species m)

private def padded (p : S.Groups) (n : ℕ) :=
  (S.forests n).image (fun u => u ::ₘ p)

private theorem padded_size (p : S.Groups) (n : ℕ) :
    (S.padded p n).card = S.F n :=
  card_image_of_injective _ (fun _ _ h => (Multiset.cons_inj_left p).mp h)

private theorem padded_mem (p : S.Groups) (hp : p.card = 2)
    (n k : ℕ) (h : n + wt (wt S.w) p = k) : S.padded p n ⊆ S.groups 3 k := by
  intro g hg
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
  exact (mem_fixed ..).mpr ⟨by simp [hp], by rw [wt_cons, (S.mem_forests ..).mp hu, h]⟩

private theorem padded_disjoint (p q : S.Groups) (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (ne : p.count 0 ≠ q.count 0) : Disjoint (S.padded p n) (S.padded q k) := by
  apply disjoint_left.mpr
  intro g hp hq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  obtain ⟨v,hv,eq⟩ := mem_image.mp hq
  have up : (0 : S.Forest) ≠ u := by
    intro h
    rw [← h, mem_forests, wt_zero] at hu
    omega
  have vp : (0 : S.Forest) ≠ v := by
    intro h
    rw [← h, mem_forests, wt_zero] at hv
    omega
  have hh := congrArg (Multiset.count (0 : S.Forest)) eq
  rw [Multiset.count_cons_of_ne vp, Multiset.count_cons_of_ne up] at hh
  exact ne hh.symm

/-- Inject three forest grades into trees by using one, two or three nonempty groups. -/
theorem root_classes (hm : 3 ≤ m) (leaf : ∃ a : S.Tree, S.w a = 1) (i : ℕ) :
    S.F (i+3) + S.F (i+2) + S.F (i+1) ≤ S.T (i+4) := by
  obtain ⟨a,ha⟩ := leaf
  let l : S.Forest := a ::ₘ 0
  have h0 : (0 : S.Forest) ≠ l := Multiset.cons_ne_zero.symm
  have wl : wt S.w l = 1 := by simp only [l, wt_cons, wt_zero, ha, add_zero]
  let p : S.Groups := 0 ::ₘ 0 ::ₘ 0
  let q : S.Groups := 0 ::ₘ l ::ₘ 0
  let r : S.Groups := l ::ₘ l ::ₘ 0
  have cp : p.count 0 = 2 := by simp [p]
  have cq : q.count 0 = 1 := by simp [q, h0]
  have cr : r.count 0 = 0 := by simp [r, h0]
  have hp := S.padded_mem p (by simp [p]) (i+3) (i+3) (by simp only [p, wt_cons, wt_zero, add_zero])
  have hq := S.padded_mem q (by simp [q]) (i+2) (i+3) (by simp only [q, wt_cons, wt_zero, wl])
  have hr := S.padded_mem r (by simp [r]) (i+1) (i+3) (by simp only [r, wt_cons, wt_zero, wl])
  have pq := S.padded_disjoint p q (i+3) (i+2) (by omega) (by omega) (by omega)
  have pr := S.padded_disjoint p r (i+3) (i+1) (by omega) (by omega) (by omega)
  have qr := S.padded_disjoint q r (i+2) (i+1) (by omega) (by omega) (by omega)
  have bound := card_le_card (union_subset (union_subset hp hq) hr)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨pr,qr⟩),
     card_union_of_disjoint pq, padded_size, padded_size, padded_size] at bound
  rw [S.tree]
  exact bound.trans (S.mono 3 m hm (i+3))

private def oneTree (n : ℕ) :=
  (S.trees n).image (fun a => a ::ₘ (0 : S.Forest))

private def added (a : S.Tree) (n : ℕ) :=
  (S.forests n).image (Multiset.cons a)

private theorem one_size (n : ℕ) : (S.oneTree n).card = S.T n :=
  card_image_of_injective _ (fun _ _ h => (Multiset.cons_inj_left _).mp h)

private theorem added_size (a : S.Tree) (n : ℕ) : (S.added a n).card = S.F n :=
  card_image_of_injective _ (fun _ _ h => (Multiset.cons_inj_right _).mp h)

private theorem one_mem (n : ℕ) : S.oneTree n ⊆ S.forests n := by
  intro u hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  rw [mem_forests, wt_cons, wt_zero, add_zero]
  exact (S.mem_trees ..).mp ha

private theorem added_mem (a : S.Tree) (n k : ℕ) (h : S.w a + n = k) :
    S.added a n ⊆ S.forests k := by
  intro u hu
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
  rw [mem_forests, wt_cons, (S.mem_forests ..).mp hr, h]

private theorem disjoint_added (a : S.Tree) (n k : ℕ) (hn : 0 < n) :
    Disjoint (S.oneTree k) (S.added a n) := by
  apply disjoint_left.mpr
  intro u h1 h2
  obtain ⟨r,_,rfl⟩ := mem_image.mp h1
  obtain ⟨s,hs,eq⟩ := mem_image.mp h2
  have he := congrArg Multiset.card eq
  rw [Multiset.card_cons, Multiset.card_cons, Multiset.card_zero] at he
  have se : s = 0 := Multiset.card_eq_zero.mp (by omega)
  rw [se,mem_forests,wt_zero] at hs
  omega

private theorem overlap (a b : S.Tree) (ha : S.w a = 1) (hb : S.w b = 2) (i : ℕ) :
    (S.added a (i+3) ∩ S.added b (i+2)).card ≤ S.F (i+1) := by
  let both := (S.forests (i+1)).image (fun r => a ::ₘ b ::ₘ r)
  have sub : S.added a (i+3) ∩ S.added b (i+2) ⊆ both := by
    intro u hu
    obtain ⟨h1,h2⟩ := mem_inter.mp hu
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h1
    obtain ⟨t,_,eq⟩ := mem_image.mp h2
    rcases Multiset.cons_eq_cons.mp eq.symm with ⟨rfl,_⟩ | ⟨_,r,hr,_⟩
    · omega
    · rw [hr, mem_forests, wt_cons] at hs
      exact mem_image.mpr ⟨r,(S.mem_forests ..).mpr (by omega),by rw [hr]⟩
  exact (card_le_card sub).trans card_image_le

/-- Count singleton forests and two overlapping classes of disconnected forests. -/
theorem forest_classes (leaf : ∃ a : S.Tree, S.w a = 1)
    (two : ∃ a : S.Tree, S.w a = 2) (i : ℕ) :
    S.T (i+4) + S.F (i+3) + S.F (i+2) ≤ S.F (i+4) + S.F (i+1) := by
  obtain ⟨a,ha⟩ := leaf
  obtain ⟨b,hb⟩ := two
  have a_mem := S.added_mem a (i+3) (i+4) (by omega)
  have b_mem := S.added_mem b (i+2) (i+4) (by omega)
  have bound := card_le_card (union_subset (S.one_mem (i+4)) (union_subset a_mem b_mem))
  rw [card_union_of_disjoint (disjoint_union_right.mpr
    ⟨S.disjoint_added a _ _ (by omega),S.disjoint_added b _ _ (by omega)⟩), one_size] at bound
  have count := card_union_add_card_inter (S.added a (i+3)) (S.added b (i+2))
  rw [added_size, added_size] at count
  have over := S.overlap a b ha hb i
  change _ ≤ S.F (i+4) at bound
  omega

theorem forest_growth (hm : 3 ≤ m) (leaf : ∃ a : S.Tree, S.w a = 1)
    (two : ∃ a : S.Tree, S.w a = 2) (i : ℕ) :
    2 * S.F (i+3) + 2 * S.F (i+2) ≤ S.F (i+4) := by
  have := S.root_classes hm leaf i
  have := S.forest_classes leaf two i
  omega

end KimPark.Species
