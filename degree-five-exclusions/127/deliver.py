"""Verify the regenerated full instances, then extract/check small standalone CNFs."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from concurrent.futures import ProcessPoolExecutor

from model import encode
from certify import HERE, CERT, sha

OUT=HERE/'instances'

def packed(path,data):
    body=gzip.compress(data,compresslevel=6,mtime=0)
    path.write_bytes(body)
    assert gzip.decompress(path.read_bytes())==data

def positive_rup(clauses,lines):
    """Second checker. A set records literals currently false under propagation."""
    db={i:c for i,c in enumerate(clauses,1)}
    last=len(clauses)
    final=False
    for j,c,h in lines:
        if j<=last or not h:raise ValueError('order or hints')
        last=j
        false=set(c)
        if any(-a in false for a in false):raise ValueError('tautology not used here')
        for k in h[:-1]:
            remain=set(db[k])-false
            if len(remain)!=1:raise ValueError('non-unit hint')
            a=remain.pop()
            if -a in false:raise ValueError('satisfied hint')
            false.add(-a)
        if set(db[h[-1]])-false:raise ValueError('no conflict')
        db[j]=c
        final|=not c
    if not final:raise ValueError('no empty clause')

def work(workitem):
    name,row,prepare=workitem
    meta=json.loads((CERT/(name+'.json')).read_text())
    archive=CERT/(name+'.lrat.gz')
    assert row==meta['profile'] and sha(archive)==meta['proof_sha256']
    c=encode(row,meta['mode'])
    n,m=c.n,len(c.cs)
    assert [n,m]==meta['dimensions']
    with TemporaryDirectory(prefix='h35-check-') as tmp:
        full=Path(tmp)/'full.cnf'
        proof=Path(tmp)/'proof.lrat'
        c.write(full)
        assert sha(full)==meta['cnf_sha256']
        proof.write_bytes(gzip.decompress(archive.read_bytes()))
        def check(cnf):
            result=subprocess.run([str(HERE/'check_lrat'),str(cnf),str(proof)],capture_output=True,check=True)
            assert result.stdout==b'VERIFIED\n'
        check(full)
        original=set()
        trace=[]
        for line in proof.read_bytes().splitlines():
            words=list(map(int,line.split()))
            p=words.index(0,1)
            assert words[-1]==0 and all(h>0 for h in words[p+1:-1])
            clause,hints=words[1:p],words[p+1:-1]
            trace.append((words[0],clause,hints))
            original.update(h for h in hints if h<=m)
        original=sorted(original)
        remap={idx:j for j,idx in enumerate(original,1)}
        core=[c.cs[idx-1] for idx in original]
        del c
        small=Path(tmp)/'core.cnf'
        with small.open('w') as f:
            print('p cnf',n,len(core),file=f)
            for cl in core:print(*cl,0,file=f)
        compact=[]
        with proof.open('w') as f:
            for j,(idx,cl,hs) in enumerate(trace,len(core)+1):
                hints=[remap[h] for h in hs]
                remap[idx]=j
                print(j,*cl,0,*hints,0,file=f)
                compact.append((j,cl,hints))
        positive_rup(core,compact)
        cnfgz,lratz=OUT/(name+'.cnf.gz'),OUT/(name+'.lrat.gz')
        if prepare:
            packed(cnfgz,small.read_bytes());packed(lratz,proof.read_bytes())
        else:
            assert gzip.decompress(cnfgz.read_bytes())==small.read_bytes()
            assert gzip.decompress(lratz.read_bytes())==proof.read_bytes()
        small.write_bytes(gzip.decompress(cnfgz.read_bytes()))
        proof.write_bytes(gzip.decompress(lratz.read_bytes()))
        check(small)
        ans=[name,str(n),str(m),str(len(core)),str(len(compact)),meta['cnf_sha256'],
             meta['proof_sha256'],sha(small),sha(proof)]
        return '\t'.join(ans)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--prepare',action='store_true')
    p.add_argument('--jobs',type=int,choices=range(1,5),default=4)
    a=p.parse_args()
    OUT.mkdir(exist_ok=True)
    cases=[]
    for I in (0,1):
        for i,line in enumerate((HERE/f'I{I}.jsonl').read_text().splitlines()):
            cases.append((f'A{I}-{i:04d}',json.loads(line),a.prepare))
    assert len({k for k,_,_ in cases})==len(cases)==3015
    header='case\tvariables\tfull_clauses\tcore_clauses\tproof_steps\tfull_cnf_sha256\tfull_lrat_gzip_sha256\tcore_cnf_sha256\tcore_lrat_sha256\n'
    with ProcessPoolExecutor(max_workers=a.jobs) as pool:
        rows=[]
        for i,r in enumerate(pool.map(work,cases,chunksize=2),1):
            rows.append(r)
            if i%250==0:print('verified',i,flush=True)
    index=header+'\n'.join(rows)+'\n'
    manifest=HERE/'manifest.tsv'
    if a.prepare:manifest.write_text(index)
    else:assert manifest.read_text()==index
    print('verified full CNF/LRAT and standalone CNF/LRAT:',len(rows),flush=True)
if __name__=='__main__':main()
