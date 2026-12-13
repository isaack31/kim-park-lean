"""Rebuild the proof of strict increase and audit its transitive axioms.

Run from the checkout with Python 3.10+, Lean 4.24.0 and GMP. All C++
outputs are untrusted natural numbers. The Lean kernel checks their
defining equations, their interpretation as counts and the inequalities.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

from witness import mixed, witness

SRC = Path(__file__).resolve().parent
ROOT = SRC.parent
SUP = ROOT / 'tmp/sup'
OUT = ROOT / 'tmp/growth'
NUMBERS = OUT / 'candidate'
ANALYTIC = ('Increment', 'GrowthBase', 'GrowthBeta', 'GrowthAverage', 'GrowthDet',
            'GrowthCut', 'GrowthTrace', 'GrowthTail')
FINITE = ('KPGrowthWide', 'GrowthBridge', 'Tree', 'TreeInc', 'TreeLam', 'TreeCert')


def compile_counter():
    flags = shlex.split(os.environ.get('CXXFLAGS', ''))
    libs = shlex.split(os.environ.get('LDFLAGS', ''))
    if sys.platform == 'darwin' and shutil.which('brew'):
        gmp = Path(subprocess.check_output(['brew', '--prefix', 'gmp'], text=True).strip())
        flags.append(f'-I{gmp}/include')
        libs.append(f'-L{gmp}/lib')
    subprocess.run([*shlex.split(os.environ.get('CXX', 'c++')), '-O3', '-std=c++17',
                    *flags, str(SRC / 'check_increments.cpp'), *libs, '-lgmpxx', '-lgmp',
                    '-o', str(NUMBERS)], check=True)


def candidate(m):
    # Parse the decimal digits as integers before emitting any Lean text.
    result = subprocess.check_output([str(NUMBERS), '--rows', str(m)], text=True)
    f, b = zip(*(line.split() for line in result.splitlines()), strict=True)
    return witness(m, f, b)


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
    compile_counter()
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
        check('GW' + str(m), candidate(m))

    for name in FINITE:
        check(name)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        # Start with the two extreme palettes. Small and large cases then
        # alternate, so the two workers have comparable loads.
        order = [0, 18, 3, 17, 4, 16, 5, 15, 6, 14, 7, 13, 8, 12, 9, 11, 10]
        rows = [pool.submit(verify, m) for m in order]
        for name in ANALYTIC:
            check(name)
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
