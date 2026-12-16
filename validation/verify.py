#!/usr/bin/env python3
"""Run the validation package and compare with recorded output. Python 3.10+."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import difflib, subprocess, sys
from hashlib import sha256
base=Path(__file__).resolve().parent

def verify_files(root):
    for line in (root/'SHA256SUMS.txt').read_text().splitlines():
        expected, path=line.split('  ',1)
        if sha256((root/path).read_bytes()).hexdigest()!=expected:
            raise RuntimeError('SHA-256 mismatch: '+path)

def task(row):
    script, log, *args=row
    res=subprocess.run([sys.executable,'-B',str(base/script),*args],cwd=base,
                        text=True,capture_output=True,encoding='utf8')
    if res.returncode:
        raise RuntimeError(script+' failed: '+res.stderr)
    old=(base/log).read_text(encoding='utf8').splitlines()
    new=res.stdout.splitlines()
    if script=='original/check_identities.py':
        # SymPy version printed by this original logger can differ locally.
        old=[s.split(' SymPy')[0] for s in old]
        new=[s.split(' SymPy')[0] for s in new]
    if old!=new:
        raise ValueError(script+'\n'+'\n'.join(difflib.unified_diff(old,new)))
    return script

if __name__=='__main__':
    if (base/'SHA256SUMS.txt').exists(): verify_files(base)
    verify_files(base/'original')
    jobs=[('recursive.py','recursive.txt'),
          ('original/check_signing.py','original/rooted_results.txt','13'),
          ('original/check_trees.py','original/tree_results.txt','15'),
          ('even_vertices.py','even_vertices.txt'),
          ('cases.py','cases.txt'),('exact.py','exact.txt'),
          ('margins.py','margins.txt'),
          ('original/check_identities.py','original/identity_results.txt')]
    with ThreadPoolExecutor(max_workers=4) as pool:
        for s in pool.map(task,jobs): print(s,'PASS',flush=True)
    print('All eight programs reproduced the recorded results.')
