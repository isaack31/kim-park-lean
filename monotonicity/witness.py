"""Generate Growth Lean rows from sequences of integers or decimal strings.

Use witness(m, f, b) for m=0 (unrestricted), witness(m, f) for 3 <= m <= 18.
Write each return value to GW{m}.lean.  Write mixed() to GMix.lean.
The producer is untrusted. Lean checks the supplied data by kernel reduction.
"""


def digits(row):
    values = tuple(map(int, row))
    if len(values) != 2301 or any(x < 0 or x.bit_length() > 4800 for x in values):
        raise ValueError("expected 2301 nonnegative coefficients of at most 4800 bits")
    return "gwDigits![" + ",\n".join(map(str, values)) + "]\n"


def witness(m, f, b=None):
    if m not in (0, *range(3, 19)):
        raise ValueError("expected palette 0 or 3..18")
    source = f"""import TreeCert
namespace KPGrowthWide
set_option maxHeartbeats 0
set_option maxRecDepth 30000
noncomputable def f{m} : Nat := """ + digits(f)
    if m == 0:
        source += "noncomputable def b0 : Nat := " + digits(b)
        source += """theorem rows0 : UnrestrictedRows f0 b0 := by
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
            source += """theorem rows18 : FiniteRows 18 f18 b18 :=
  finite_spec (forests_fast (by decide +kernel) (by decide +kernel))
    (testGroups_spec (by decide +kernel))
#print axioms rows18
"""
        else:
            source += f"""theorem tested{m} : FiniteRows {m} f{m} b{m} ∧ increases f{m} (b{m} {m}) f{m} (b{m} {m}) = true :=
  passes_spec (by decide +kernel)

theorem rows{m} : FiniteRows {m} f{m} b{m} := tested{m}.1
theorem inc{m} : increases f{m} (b{m} {m}) f{m} (b{m} {m}) = true := tested{m}.2
#print axioms tested{m}
"""
    return source + "end KPGrowthWide\n"


def mixed():
    return """import GW0
import GW18
namespace KPGrowthWide
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem testedMixed : increases f18 (b18 18) f0 b0 = true := testInc_spec (by decide +kernel)
#print axioms testedMixed
end KPGrowthWide
"""
