"""Create or independently re-check the catalogue-coverage certificates."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

from certify import HERE,sha,trim
from cover import families,name,encode_cover
from deliver import positive_rup

OUT=HERE/'coverage'

def one(task):
    fam,create=task
    tag=name(fam)
    c,blocks=encode_cover(fam)
    gzcnf=OUT/(tag+'.cnf.gz');gzproof=OUT/(tag+'.lrat.gz')
    with TemporaryDirectory(prefix='h35-cover-') as tmp:
        cnf=Path(tmp)/'full.cnf';pr=Path(tmp)/'proof.lrat'
        c.write(cnf)
        if create:
            raw=Path(tmp)/'raw.lrat'
            p=subprocess.run(['cadical','-q','--lrat','--no-binary',str(cnf),str(raw)],capture_output=True)
            if p.returncode!=20:raise RuntimeError((tag,p.returncode,p.stdout[-200:]))
            first=next((i for i,cl in enumerate(c.cs,1) if not cl),None)
            if first:pr.write_text(f'{len(c.cs)+1} 0 {first} 0\n')
            else:trim(raw,pr,len(c.cs))
            gzcnf.write_bytes(gzip.compress(cnf.read_bytes(),mtime=0))
            gzproof.write_bytes(gzip.compress(pr.read_bytes(),mtime=0))
        assert gzip.decompress(gzcnf.read_bytes())==cnf.read_bytes()
        pr.write_bytes(gzip.decompress(gzproof.read_bytes()))
        p=subprocess.run([str(HERE/'check_lrat'),str(cnf),str(pr)],capture_output=True)
        if p.returncode:raise RuntimeError((tag,p.stderr))
        def steps():
            with pr.open() as lines:
                for line in lines:
                    nums=list(map(int,line.split()))
                    k=nums.index(0,1)
                    if nums[-1]!=0 or any(h<=0 for h in nums[k+1:-1]):
                        raise ValueError('invalid ordered RUP trace')
                    yield nums[0],nums[1:k],nums[k+1:-1]
        positive_rup(c.cs,steps())
        return '\t'.join(map(str,[tag,blocks,c.n,len(c.cs),sha(cnf),sha(pr)]))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--create',action='store_true')
    p.add_argument('--jobs',type=int,choices=range(1,5),default=1)
    a=p.parse_args();OUT.mkdir(exist_ok=True)
    rows=['case\tblocked_colorings\tvariables\tclauses\tcnf_sha256\tlrat_sha256']
    with ProcessPoolExecutor(max_workers=a.jobs) as pool:
        for row in pool.map(one,[(f,a.create) for f in families()]):
            rows.append(row);print(row.split('\t')[0],'verified',flush=True)
    body='\n'.join(rows)+'\n'
    if a.create:(OUT/'manifest.tsv').write_text(body)
    else:assert body==(OUT/'manifest.tsv').read_text()
    print('catalogue coverage:',len(rows)-1,flush=True)
if __name__=='__main__':main()
