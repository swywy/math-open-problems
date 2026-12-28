#!/usr/bin/env python3
"""Run all integer checks and tests. Pass --lean to additionally rebuild the Lean proofs."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
DATA = ROOT / 'data'


def run(*args,compare=None):
    print('>', 'python3', *map(str,args), flush=True)
    result = subprocess.run([sys.executable,*args], cwd=ROOT, check=True,
                            stdout=subprocess.PIPE if compare else None, text=True,
                            encoding='utf-8')
    if compare:
        expected=(DATA/compare).read_text(encoding='utf-8')
        if expected!=result.stdout:
            raise ValueError(f'output differs from data/{compare}')
        print('PASS matches',compare,flush=True)


def integrity():
    f=ROOT/'SHA256SUMS'
    if f.is_file():
        entries=f.read_text(encoding='utf-8').splitlines()
        for row in entries:
            digest,path=row.split('  ',1)
            target=(ROOT/path).resolve()
            if ROOT not in target.parents or hashlib.sha256(target.read_bytes()).hexdigest()!=digest:
                raise ValueError(f'integrity check failed for {path}')
        print('PASS package manifest,',len(entries),'files',flush=True)


def main():
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--lean',nargs='?',const='lean',metavar='EXECUTABLE',
                      help='also run the combined Lean 4.19.0 check, optionally specifying its path')
    args.add_argument('--report',action='store_true',help='also typeset the PDF (extra dependencies)')
    options=args.parse_args()
    integrity()
    run('-m','unittest','discover','-s','tests','-v')
    run('verify.py',compare='pairs.log')
    run('verify_active.py',compare='active.log')
    run('verify_bounds.py',compare='bounds.log')
    run('verify_series.py',compare='series_audit.log')
    run('verify_extra.py',compare='extras.log')
    run('-m','src.direct',compare='direct.log')
    run('-m','src.lean_data')
    run('-m','src.series_lean')
    print('PASS Python checks, archived outputs and generated Lean data',flush=True)
    if options.lean:
        run('formal/check.py','--lean',options.lean,'--replay','--statements','--periodic','--series')
    else:
        print('No Lean build requested. Use --lean for a fresh kernel check and replay.',flush=True)
    if options.report:
        run('report/build.py')


if __name__=='__main__':
    main()
