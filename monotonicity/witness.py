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
            source += f"""theorem tested{m} : growth.FiniteRows {m} f{m} b{m} ∧ increases {m} f{m} (b{m} {m}) f{m} (b{m} {m}) :=
  passes_spec (by decide +kernel)

theorem rows{m} : growth.FiniteRows {m} f{m} b{m} := tested{m}.1
theorem inc{m} : increases {m} f{m} (b{m} {m}) f{m} (b{m} {m}) := tested{m}.2
#print axioms tested{m}
"""
    return source + "end KPGrowthWide\n"


def mixed():
    return """import GW0
import GW18
namespace KPGrowthWide
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem testedMixed : increases 18 f18 (b18 18) f0 b0 := testInc_spec (by decide +kernel)
#print axioms testedMixed
end KPGrowthWide
"""


def profiles():
    """Each of the nine existing boxes gains a backward secant at 0.99."""
    from fractions import Fraction
    from Supremum.boxes import box, sample
    s = """import GrowthBox

namespace KimPark.Increment
open KimPark.Sharp.Cert KPWide
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.style.longLine false
"""
    for k in range(3, 12):
        _, b, _, d = box(k)
        back = sample(k, b*Fraction(99, 100), d)
        l = "0.53" if k == 3 else "0.471"
        v = {3: "0.582", 4: "0.54", 5: "0.53", 6: "0.523"}.get(k, "0.5223")
        if k == 11:
            args, m = " {m : ℕ} (hm : 11 ≤ m)", "m"
            proof = "wide_prefix hm (by decide +kernel) (by decide +kernel)"
        else:
            args, m = "", str(k)
            proof = f"finite_prefix rows{k} (by decide) (by decide) (by decide +kernel)"
        s += f"""
private def back{k} : Sample := {back}

private theorem band{k}{args} : ∃ r η, Profile {m} r η := by
  have pr : PrefixOK {m} {k} Case{k}.data := by
    unfold Case{k}.data
    exact {proof}
  exact profile Case{k}.rect back{k} {l} {v} pr (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
"""
    return s + """
theorem all_profiles (m : ℕ) (hm : 3 ≤ m) : ∃ r η, Profile m r η := by
  by_cases h : 11 ≤ m
  · exact band11 h
  interval_cases m
""" + "".join(f"  · exact band{k}\n" for k in range(3, 11)) + """
end KimPark.Increment
"""
