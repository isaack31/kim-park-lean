import TreeLam
import TreeInc

/-! Check the forest identity, group identities and all consecutive ratios
with one reduction. The equations used by the decoder follow separately. -/

namespace KPGrowthWide

def passes (m f : ℕ) (b : ℕ → ℕ) :=
  testSmall f && testGroups m f b &&
    fastDeriv f == cut (f * testLam (b m <<< bits)) && testInc f (b m) f (b m) == 0

theorem passes_spec {m f : ℕ} {b : ℕ → ℕ} (test : passes m f b = true) :
    FiniteRows m f b ∧ increases f (b m) f (b m) = true := by
  simp only [passes,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨⟨s,g⟩,e⟩,i⟩ := test
  exact ⟨finite_spec (forests_fast s e) (testGroups_spec g), testInc_spec i⟩

end KPGrowthWide
