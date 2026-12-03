"""Enumerate all terminal cases twice and check the packaged ordered-RUP proofs."""
import argparse
import concurrent.futures
import csv
import gzip
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import catalogue

ROOT = Path(__file__).resolve().parent
CERT = ROOT / 'certificates'
HEADER = ('case', 'encoding', 'lrat_gz_sha256')


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as source:
        for block in iter(lambda: source.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def build_tools(directory, independent=False):
    enumerator = directory / 'profile_counts'
    checker = directory / 'check_lrat'
    subprocess.run(['c++','-std=c++17','-O2',str(ROOT / 'profile_counts.cpp'),'-o',str(enumerator)], check=True)
    if independent:
        subprocess.run(['cc','-std=gnu11','-O2',str(ROOT / 'check_lrat_independent.c'),'-o',str(checker)], check=True)
    else:
        subprocess.run(['c++','-std=c++17','-O2',str(ROOT / 'check_lrat.cpp'),'-o',str(checker)], check=True)
    return enumerator, checker


def verify_one(task):
    name, item, variant, checker, tmp, expected, compiled, record_hash = task
    archive = CERT / (name + '.lrat.gz')
    if digest(archive) != expected:
        raise ValueError(f'certificate hash mismatch for {name}')
    with tempfile.TemporaryDirectory(dir=tmp) as work:
        cnf = Path(work) / 'graph.cnf'
        proof = Path(work) / 'graph.lrat'
        formula = catalogue.encode(item, variant)
        size = (str(formula.nvars), str(len(formula.clauses)))
        formula.write(cnf)
        del formula
        checksum = digest(cnf) if compiled is not None or record_hash else None
        if compiled is not None and size + (checksum,) != compiled:
            raise ValueError(f'regenerated DIMACS differs for {name}')
        with gzip.open(archive, 'rb') as src, proof.open('wb') as dst:
            shutil.copyfileobj(src, dst, 1024 * 1024)
        subprocess.run([str(checker), str(cnf), str(proof)], check=True,
                       stdout=subprocess.DEVNULL)
        return (name,) + size + (checksum,)


def read_inventory(all_cases):
    with (CERT / 'manifest.tsv').open(newline='') as f:
        rows = csv.reader(f, delimiter='\t')
        if tuple(next(rows)) != HEADER:
            raise ValueError('invalid manifest header')
        result = {}
        for name, variant, checksum in rows:
            if name in result:
                raise ValueError(f'duplicate certificate {name}')
            result[name] = (variant, checksum)
    with (CERT / 'open.tsv').open() as f:
        if next(f).strip() != 'case':
            raise ValueError('invalid open-case list header')
        pending = [line.strip() for line in f]
    files = {p.name[:-8] for p in CERT.glob('*.lrat.gz')}
    if files != result.keys() or len(set(pending)) != len(pending) or files.intersection(pending):
        raise ValueError('inconsistent proof inventory')
    if files.union(pending) != set(all_cases):
        raise ValueError('terminal cases and proof inventory disagree')
    conditional = {n for n,(v,_) in result.items() if v in ('mixed-tag','noarc','global','quick','local')}
    if conditional:
        required = {n for n in all_cases if n.startswith('twosq-') and not n.startswith('twosq-0-00-')}
        if required - files or required & conditional:
            raise ValueError('missing independent diagonal-lemma premises')
    if any('cycle' in v.split('-') for v,h in result.values()):
        required = {n for n in all_cases if n.startswith('frame-') and not n.startswith('frame-00-')}
        if required - files or any('cycle' in result[n][0].split('-') for n in required):
            raise ValueError('incomplete single-square diagonal lemma')
    if any(n.startswith('twosq-') for n in files):
        needed = {n for n in all_cases if n.startswith('square-2-')}
        if needed - files:
            raise ValueError('missing B=2, I=2 premises')
    if any(n.startswith('frame-') and v not in ('base',) for n,(v,h) in result.items()):
        needed = {n for n in all_cases if n.startswith('square-1-')}
        if needed - files:
            raise ValueError('missing B=1, I=4 premises')
    return result, set(pending)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--counts-only', action='store_true')
    ap.add_argument('--allow-partial', action='store_true', help='allow an explicitly nonempty open-case list')
    ap.add_argument('--case', action='append', help='verify this named proof (repeatable)')
    ap.add_argument('--emit', nargs=2, metavar=('CASE','FILE'), help='write a regenerated DIMACS instance')
    ap.add_argument('--jobs', type=int, choices=range(1,5), default=1)
    ap.add_argument('--independent-checker', action='store_true', help='compile and use the independent C LRAT checker')
    ap.add_argument('--index-out', type=Path, help='write the hash index after a full successful check')
    args = ap.parse_args()
    if args.index_out and (args.case or args.emit or args.counts_only):
        ap.error('--index-out requires a full check')
    os.chdir(ROOT)
    with tempfile.TemporaryDirectory(prefix='h35-verify-') as work:
        tmp = Path(work)
        enumerator, checker = build_tools(tmp, args.independent_checker)
        all_cases = catalogue.graph_catalogue(enumerator)
        print(f'Independent enumerations agree on {len(all_cases)} terminal cases.', flush=True)
        if args.counts_only:
            return
        rows, pending = read_inventory(all_cases)
        print(f'{len(rows)} certified; {len(pending)} open.', flush=True)
        if args.emit:
            name, dest = args.emit
            catalogue.encode(all_cases[name], rows.get(name, ('base',))[0]).write(dest)
            return
        if pending and not args.case and not args.allow_partial:
            raise ValueError('unresolved cases remain; a complete exclusion has not been verified')
        names = args.case or sorted(rows)
        compiled = {}
        index = CERT / 'instances.tsv'
        if index.exists():
            with index.open(newline='') as f:
                records = csv.reader(f, delimiter='\t')
                if next(records) != ['case','variables','clauses','cnf_sha256']:
                    raise ValueError('invalid DIMACS index header')
                for name, variables, clauses, checksum in records:
                    if name in compiled:
                        raise ValueError(f'duplicate DIMACS record {name}')
                    compiled[name] = (variables, clauses, checksum)
            if compiled.keys() != rows.keys():
                raise ValueError('DIMACS index and certificate inventory disagree')
        tasks = [(name, all_cases[name], rows[name][0], checker, tmp, rows[name][1], compiled.get(name), bool(args.index_out)) for name in names]
        checked = []
        if args.jobs == 1:
            for i, task in enumerate(tasks,1):
                checked.append(verify_one(task))
                if i % 1000 == 0: print(f'Checked {i}/{len(tasks)}.',flush=True)
        else:
            with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
                for i, record in enumerate(pool.map(verify_one, tasks, chunksize=4),1):
                    checked.append(record)
                    if i % 1000 == 0: print(f'Checked {i}/{len(tasks)}.',flush=True)
        if args.index_out:
            temporary = args.index_out.with_suffix('.tmp')
            with temporary.open('w') as f:
                print('case','variables','clauses','cnf_sha256',sep='\t',file=f)
                for row in sorted(checked): print(*row,sep='\t',file=f)
            temporary.replace(args.index_out)
        print(f'VERIFIED {len(tasks)} LRAT certificates.')


if __name__ == '__main__':
    main()
