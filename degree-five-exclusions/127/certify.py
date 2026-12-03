"""Solve profiles and check the exact proof bytes archived for each DIMACS."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import mmap
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

from model import encode

HERE=Path(__file__).resolve().parent
CERT=HERE/'certificates'

def sha(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def trim(src,dst,original):
    need=set()
    chosen=[]
    with src.open('rb') as f:
        if src.stat().st_size:
            with mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as mm:
                end=len(mm)
                while end and mm[end-1]==10:end-=1
                while end:
                    start=mm.rfind(b'\n',0,end)+1
                    sep=mm.find(b' ',start,end)
                    if sep<0:raise ValueError('invalid CaDiCaL LRAT')
                    idx=int(mm[start:sep])
                    if mm[sep+1]!=100 and (idx in need or not chosen):
                        row=mm[start:end]
                        words=list(map(int,row.split()))
                        pivot=words.index(0,1)
                        if not chosen and pivot!=1:raise ValueError('no terminal empty clause')
                        assert words[-1]==0
                        need.discard(idx)
                        need.update(h for h in words[pivot+1:-1] if h>original)
                        chosen.append(row+b'\n')
                    if chosen and not need:break
                    end=start-1
    if need or not chosen:raise ValueError('incomplete trace')
    with dst.open('wb') as f:f.writelines(reversed(chosen))

def one(item):
    case,row,limit,verify,mode=item
    archive=CERT/(case+'.lrat.gz')
    record=CERT/(case+'.json')
    if record.exists() and not verify:return case,'existing'
    if verify:
        meta=json.loads(record.read_text())
        mode=meta['mode']
        assert meta['profile']==row and sha(archive)==meta['proof_sha256']
    with tempfile.TemporaryDirectory(prefix='h35-127-') as name:
        tmp=Path(name)
        cnf,raw,proof=(tmp/s for s in ('graph.cnf','cadical.lrat','trim.lrat'))
        c=encode(row,mode)
        number=len(c.cs)
        initial_empty=next((j for j,cl in enumerate(c.cs,1) if not cl),None)
        c.write(cnf)
        dimensions=[c.n,number]
        del c
        digest=sha(cnf)
        if verify:
            assert meta['dimensions']==dimensions and meta['cnf_sha256']==digest
            with gzip.open(archive,'rb') as f,proof.open('wb') as out:shutil.copyfileobj(f,out)
        else:
            try:
                res=subprocess.run(['cadical','-q','--lrat','--no-binary',str(cnf),str(raw)],
                                   capture_output=True,timeout=limit)
            except subprocess.TimeoutExpired:return case,'timeout'
            if res.returncode!=20:raise RuntimeError((case,res.returncode,res.stdout[-500:],res.stderr[-500:]))
            if initial_empty is not None:
                proof.write_text(f'{number+1} 0 {initial_empty} 0\n')
            else:trim(raw,proof,number)
        checked=subprocess.run([str(HERE/'check_lrat'),str(cnf),str(proof)],capture_output=True)
        if checked.returncode:raise RuntimeError((case,checked.stderr))
        if not verify:
            partial=archive.with_suffix('.tmp')
            with proof.open('rb') as f,partial.open('wb') as blob:
                with gzip.GzipFile(filename='',fileobj=blob,mode='wb',mtime=0,compresslevel=3) as out:
                    shutil.copyfileobj(f,out)
            partial.replace(archive)
            meta=dict(profile=row,mode=mode,dimensions=dimensions,cnf_sha256=digest,proof_sha256=sha(archive))
            record.write_text(json.dumps(meta,separators=(',',':'))+'\n')
        return case,'verified'

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--jobs',type=int,default=3,choices=range(1,5))
    p.add_argument('--seconds',type=int,default=8)
    p.add_argument('--verify',action='store_true')
    p.add_argument('--list',type=Path)
    p.add_argument('--mode',default='base')
    a=p.parse_args()
    cases=set(a.list.read_text().split()) if a.list else None
    CERT.mkdir(exist_ok=True)
    items=[]
    for I in (1,0):
        for i,line in enumerate((HERE/f'I{I}.jsonl').read_text().splitlines()):
            case=f'A{I}-{i:04d}'
            if (cases is None or case in cases) and (a.verify or not (CERT/(case+'.json')).exists()):
                items.append((case,json.loads(line),a.seconds,a.verify,a.mode))
    counts={}
    begin=time.monotonic()
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as pool:
        for case,status in pool.map(one,items,chunksize=1):
            counts[status]=counts.get(status,0)+1
            print(case,status,flush=True)
    print('count',counts,'elapsed',round(time.monotonic()-begin,1),flush=True)
if __name__=='__main__':main()
