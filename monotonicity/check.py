"""Rebuild Theorem 1 and the sharp increment bounds, then audit their axioms.

Run with Python 3.10+ and Lean 4.24.0. Lean generates the candidate
coefficients. The C++ check is independent of this proof.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys

from witness import mixed, profiles, witness

SRC = Path(__file__).resolve().parent
ROOT = SRC.parent
sys.path.insert(0, str(ROOT))
SUP = ROOT / 'tmp/sup'
OUT = ROOT / 'tmp/growth'
ANALYTIC = ('Increment', 'GrowthBase', 'GrowthBeta', 'GrowthAverage', 'GrowthCut',
            'GrowthDet', 'GrowthCovariance', 'GrowthTrace', 'GrowthTransfer',
            'GrowthBand', 'GrowthBox', 'GrowthLip')
FINITE = ('KPGrowthWide', 'GrowthBridge', 'Tree', 'TreeInc', 'TreeLam', 'TreeCert')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reuse-supremum', action='store_true',
                        help='reuse an unchanged build from python3 Supremum/check.py')
    parser.add_argument('--jobs', choices=(1, 2), type=int, default=2,
                        help='concurrent palette checks (use 1 on memory-limited machines)')
    args = parser.parse_args()
    os.chdir(ROOT)
    if not args.reuse_supremum:
        subprocess.run([sys.executable, 'Supremum/check.py'], check=True)
    if not (SUP / 'Sharp.olean').is_file():
        parser.error('run without --reuse-supremum to build Sharp.olean first')
    OUT.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    lake_path = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], text=True)
    env['LEAN_PATH'] = os.pathsep.join((str(OUT), str(SUP), lake_path.strip()))

    def check(name, generated=None):
        path = (SRC if generated is None else OUT) / (name + '.lean')
        if generated is not None:
            path.write_text(generated, encoding='utf-8')
        print('Checking', name, flush=True)
        subprocess.run(['lean', '-j2', '-s65536', '-o', str(OUT / (name + '.olean')),
                        str(path.relative_to(ROOT))], check=True, env=env)

    def verify(m):
        check('GW' + str(m), witness(m))

    for name in FINITE:
        check(name)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        # Start with the two extreme palettes. Small and large cases then
        # alternate, so the two workers have comparable loads.
        order = [0, 18, 3, 17, 4, 16, 5, 15, 6, 14, 7, 13, 8, 12, 9, 11, 10]
        rows = [pool.submit(verify, m) for m in order]
        for name in ANALYTIC:
            check(name)
        check('GBands', profiles())
        check('GrowthTail')
        for row in rows:
            row.result()
    check('GMix', mixed())
    check('GrowthFinite')
    check('Growth')
    check('GrowthApproach')
    check('GrowthLimit')
    check('GrowthComplete')


if __name__ == '__main__':
    main()
