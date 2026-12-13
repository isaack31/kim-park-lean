"""Emit small Lean modules, one per palette, to bound peak memory.

The shared kpRow! elaborator proposes the integers. Only kernel-checked
recurrences and comparisons enter the proof. Zero denotes the diagonal.
"""


def witness(m):
    if m not in (0, *range(3, 19)):
        raise ValueError("expected palette 0 or 3..18")
    source = f"""import TreeCert
namespace KPGrowthWide
open KPFinite.Window (growth)
set_option maxHeartbeats 0
set_option maxRecDepth 30000
noncomputable def f{m} : Nat := kpRow! growth {m} 0
"""
    if m == 0:
        source += "noncomputable def b0 : Nat := kpRow! growth 0 1\n"
        source += """theorem rows0 : growth.UnrestrictedRows f0 b0 := by
  refine ⟨testSmall_spec _ (by decide +kernel), ?_, testSmall_spec _ (by decide +kernel), ?_⟩
  · rw [← fastDeriv_eq, ← testLam_eq]
    decide +kernel
  · rw [← fastDeriv_eq, ← testLam_eq]
    decide +kernel
#print axioms rows0
"""
    else:
        source += f"noncomputable def b{m} := testBuild f{m} {m}\n"
        if m == 18:
            source += """theorem rows18 : growth.FiniteRows 18 f18 b18 :=
  KPFinite.Window.finite_spec (forests_fast (by decide +kernel) (by decide +kernel))
    (testGroups_spec (by decide +kernel))
#print axioms rows18
"""
        else:
            source += f"""theorem tested{m} : growth.FiniteRows {m} f{m} b{m} ∧ increases f{m} (b{m} {m}) f{m} (b{m} {m}) :=
  passes_spec (by decide +kernel)

theorem rows{m} : growth.FiniteRows {m} f{m} b{m} := tested{m}.1
theorem inc{m} : increases f{m} (b{m} {m}) f{m} (b{m} {m}) := tested{m}.2
#print axioms tested{m}
"""
    return source + "end KPGrowthWide\n"


def mixed():
    return """import GW0
import GW18
namespace KPGrowthWide
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem testedMixed : increases f18 (b18 18) f0 b0 := testInc_spec (by decide +kernel)
#print axioms testedMixed
end KPGrowthWide
"""
