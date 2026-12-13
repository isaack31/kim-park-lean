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
from Supremum import boxes

DEST = ROOT / 'tmp/sup'


def witness(m):
    # The elaborator generates numerals. Only the kernel checks count.
    text = f"""import Bridge
namespace KPWide
open KPFinite.Window (wide)
set_option maxHeartbeats 0
set_option maxRecDepth 10000
noncomputable def f{m} : Nat := kpRow! wide {m or 0} 0
"""
    if m is None:
        text += """noncomputable def bNone : Nat := kpRow! wide 0 1
theorem rowsNone : wide.UnrestrictedRows fNone bNone :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem witness : 23199 * wide.coeff fNone 1450 < 10000 * wide.coeff bNone 1450 :=
  by decide +kernel
"""
    else:
        text += f"""noncomputable def b{m} := wide.build f{m} {m}
theorem rows{m} : wide.FiniteRows {m} f{m} b{m} :=
  KPFinite.Window.finite_spec (by decide +kernel) (by decide +kernel)
"""
        if m < 11:
            text += f"theorem low{m} : below f{m} (b{m} {m}) = true := by decide +kernel\n"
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

    def independent(items):
        # Only the Lean processes run in parallel. The box generator uses counts.N.
        with ThreadPoolExecutor(max_workers=2) as pool:
            jobs = [pool.submit(check, name, source) for name, source in items]
            for job in jobs:
                job.result()

    check('Bridge')
    independent(('W'+str(m), witness(m)) for m in [None, *range(11, 2, -1)])
    check('Finite')
    check('Conclusion')
    check('BoxBridge')
    check('BoxProof')
    independent(('Box'+str(c), boxes.witness(c)) for c in range(11, 2, -1))
    check('Sharp')


if __name__ == '__main__':
    main()
