"""Generate untrusted witnesses and check them with the Lean kernel.

Run from the checkout root with python3 Supremum/check.py. The main library
retains its lightweight 90-term check. This target verifies the 1451-order
window, the endpoint certificates and the unconditional sharp theorem.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import verify_trees as counts
from Supremum import boxes

DEST = ROOT / 'tmp/sup'
SRC = ROOT / 'Conjectures'


def part(s, start, end):
    return s[s.index(start):s.index(end, s.index(start))]


def generate_decoder():
    # Instantiate the original *proof source*, not its theorem statements alone.
    # No extra code or constants from the original 90-term data are needed.
    finite = (SRC / 'KPFinite.lean').read_text()
    decode = (SRC / 'KPDecode.lean').read_text()
    source = """import Conjectures.KPComplete
namespace KPWide
open Lean Elab Term in
elab "wide![" ds:num,* "]" : term => do
  let mut v := 0
  for x in ds.getElems.reverse do
    v := (v <<< 6100) + x.getNat
  return mkRawNatLit v

open KPFinite (checks checks_spec evalSum msetTerm groupTerm)
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def bits : Nat := 6100
def N : Nat := 1450
"""
    source += part(finite, 'def coeff', '/-- Sum over')
    source += part(finite, '/-- The Euler', 'def checks')
    source += part(finite, 'def small', 'def marginOK')
    source += part(finite, '/-- Exact, packed', 'theorem margin_spec')
    source += decode[decode.index('theorem small_zero'):]
    # 1450^3 * 2^(2*3025) < 2^6100. These inequalities are re-proved in Lean.
    source = source.replace('184', '3025').replace('≤ 6', '≤ 11')
    source = source.replace(' 6 ≤', ' 11 ≤').replace(' 6 * (L', ' 11 * (L')
    return source.replace('end KPFinite', '''def below (f b : Nat) : Bool :=
  checks (fun i => 1000 * coeff b i < 2321 * coeff f i) N

end KPWide''')


def digits(row):
    return 'wide![' + ',\n'.join(map(str, row)) + ']\n'


def witness(m):
    counts.N = 1450
    f, b = counts.series_by_groups(m)
    text = f"""import KPWide
namespace KPWide
set_option maxHeartbeats 0
set_option maxRecDepth 10000
noncomputable def f{m} : Nat := """ + digits(f)
    if m is None:
        text += 'noncomputable def bNone : Nat := ' + digits(b)
        text += """theorem rowsNone : UnrestrictedRows fNone bNone := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem witness : 23199 * coeff fNone 1450 < 10000 * coeff bNone 1450 := by decide +kernel
"""
    else:
        text += f"""noncomputable def b{m} := build f{m} {m}
theorem rows{m} : FiniteRows {m} f{m} b{m} :=
  finite_spec (by decide +kernel) (by decide +kernel)
theorem low{m} : below f{m} (b{m} {m}) = true := by decide +kernel
"""
    return text + 'end KPWide\n'


def main():
    os.chdir(ROOT)
    DEST.mkdir(parents=True, exist_ok=True)
    subprocess.run(['lake', 'build'], check=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(DEST) + os.pathsep + subprocess.check_output(
        ['lake', 'env', 'printenv', 'LEAN_PATH'], text=True).strip()

    def check(name, generated=None):
        path = Path('Supremum') / (name + '.lean')
        if generated is not None:
            path = Path('tmp/sup') / path.name
            path.write_text(generated)
        print('Checking', name, flush=True)
        subprocess.run(['lean', '-j2', '-s', '65536', '-o', str(DEST / (name+'.olean')), str(path)],
                       check=True, env=env)

    check('KPWide', generate_decoder())
    check('Bridge')
    def independent(items):
        # Generate sequentially, since both generators use counts.N.
        # Only the independent Lean subprocesses run concurrently.
        with ThreadPoolExecutor(max_workers=2) as pool:
            jobs = [pool.submit(check, name, source) for name, source in items]
            for job in jobs:
                job.result()

    independent(('W'+str(m), witness(m)) for m in [None, *range(11, 2, -1)])
    check('Finite')
    check('Conclusion')
    check('BoxBridge')
    independent(('Box'+str(c), boxes.witness(c)) for c in range(11, 2, -1))
    check('Sharp')


if __name__ == '__main__':
    main()
