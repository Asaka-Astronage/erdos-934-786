"""Reproduce the full verification without a SAT solver. Run from any directory."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent

def cmd(args):
    print('+',' '.join(map(str,args)),flush=True)
    subprocess.run(args,cwd=HERE,check=True)

def checker_tests(checker):
    with TemporaryDirectory(prefix='h35-negative-') as d:
        cnf=Path(d)/'test.cnf';proof=Path(d)/'test.lrat'
        cnf.write_text('p cnf 2 3\n1 0\n-1 0\n1 2 0\n')
        for text,ok in [('4 0 1 2 0\n',True),('4 0 1 0\n',False),
                        ('4 0 3 2 0\n',False),('4 0 4 0\n',False),
                        ('3 d 1 0\n4 0 1 2 0\n',False),('',False)]:
            proof.write_text(text)
            r=subprocess.run([str(checker),str(cnf),str(proof)],capture_output=True)
            if (r.returncode==0)!=ok:raise RuntimeError('checker control failed')
        print('LRAT checker controls: 1 accepted, 5 rejected',flush=True)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--jobs',type=int,choices=range(1,5),default=4)
    args=ap.parse_args()
    cmd(['c++','-std=c++17','-O2','check_lrat.cpp','-o','check_lrat'])
    checker_tests(HERE/'check_lrat')
    with TemporaryDirectory(prefix='h35-profiles-') as d:
        for I in (0,1):
            out=Path(d)/f'I{I}.jsonl'
            cmd([sys.executable,'profiles.py',str(I),'--output',str(out)])
            assert out.read_bytes()==(HERE/out.name).read_bytes()
    for script in ('audit.py','audit_counts.py','audit_model.py','audit_profiles.py'):
        cmd([sys.executable,script])
    cmd([sys.executable,'verify_cover.py','--jobs',str(args.jobs)])
    cmd([sys.executable,'deliver.py','--jobs',str(args.jobs)])
    print('VERIFIED: 3015 terminal profiles and all 23 catalogue coverage certificates',flush=True)
if __name__=='__main__':main()
