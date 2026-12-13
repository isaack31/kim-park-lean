import TreeLam
import TreeInc

/-! Check the forest identity, group identities and all consecutive ratios
with one reduction. The equations used by the decoder follow separately. -/

namespace KPGrowthWide
open KPFinite.Window (growth)

def passes (m f : ℕ) (b : ℕ → ℕ) :=
  testSmall f && testGroups m f b &&
    fastDeriv f == growth.cut (f * testLam (b m <<< bits)) && testInc m f (b m) f (b m) == 0

theorem passes_spec {m f : ℕ} {b : ℕ → ℕ} (test : passes m f b = true) :
    growth.FiniteRows m f b ∧ increases m f (b m) f (b m) := by
  simp only [passes,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨⟨s,g⟩,e⟩,i⟩ := test
  exact ⟨KPFinite.Window.finite_spec (forests_fast s e) (testGroups_spec g), testInc_spec i⟩

end KPGrowthWide
