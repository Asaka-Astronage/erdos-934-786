"""Rooted cases used by the graph encoders and independent enumeration audits."""
from collections import Counter
from dataclasses import replace
from itertools import combinations, combinations_with_replacement, permutations
import subprocess

import regular
import square_profiles
import profile_events
from square_frame import filtered, overlap_cap


def check_coarse():
    expected=regular.cases()
    for b in range(1,4):
        found=set()
        # Rows represent directions, columns represent distinct excess-parent
        # vertices. Select 5 unlabeled rows before forgetting the column order.
        for cols in range(1,b+1):
            for rows in combinations_with_replacement(range(1<<cols),5):
                blocks=tuple(tuple(i for i,m in enumerate(rows) if m&(1<<c)) for c in range(cols))
                if min(map(len,blocks))>=2 and sum(map(len,blocks))-cols==b:
                    found.add(regular.canonical(blocks))
        if found!=set(regular.parent_types(b)):
            raise ValueError(f'parent enumeration mismatch at B={b}')
        for k,block in enumerate(sorted(found),1):
            for j in range(7):
                possible=(all(len(s)<=3 for s in block)
                          and 10*b+5*j+6*sum(len(s)==3 for s in block)<=31)
                if (f'square-{b}-{k:02}-{j}' in expected)!=possible:
                    raise ValueError(f'root budget mismatch at {block},{j}')
    counts={j:set() for j in range(7)}
    for bars in combinations(range(30),4):
        stops=(-1,)+bars+(30,)
        n=tuple(b-a-1 for a,b in zip(stops,stops[1:]))
        parent=sum(i*v for i,v in enumerate(n,1))
        if (80-parent)%2: continue
        j=(80-parent)//2
        if not 0<=j<=6: continue
        dh=sum(v*i*(5-i) for i,v in enumerate(n,1))
        medges=sum(v*(5-i) for i,v in enumerate(n,1))//2
        surplus=dh-5*medges
        if 0<=n[3]-4*n[0]<=surplus<=3*j:
            counts[j].add(n)
    for j in range(7):
        if counts[j]!=set(regular.degree_types(j)):
            raise ValueError(f'degree enumeration mismatch at J={j}')


def graph_catalogue(binary=None):
    """With binary given, compare the actual signature sets of both algorithms."""
    if binary:
        check_coarse()
        import pair_matrices
        for b in (1,2):
            a=pair_matrices.tables(b)
            if list(map(set,a))!=pair_matrices.independent(b):
                raise ValueError(f'parent-table enumeration mismatch for {b}')
    result={}
    from_groups={}
    if binary:
        for b in (1,2,3): from_groups.update(square_profiles.solve_by_groups(b))
    for name,c in regular.cases().items():
        if c.b==0:
            signatures=profile_events.profiles(c)
            if binary:
                check=subprocess.check_output([str(binary),str(c.j),*map(str,c.counts)],text=True)
                other=[tuple(map(int,line.split())) for line in check.splitlines()]
                if other!=signatures:
                    raise ValueError(f'direction signature mismatch for {name}')
            if c.j==6:
                if len(signatures)!=1: raise ValueError('unexpected six-pentagon profile count')
                actual=[0]*32
                for mask in c.masks: actual[sum(1<<i for i in mask)]+=1
                if profile_events.canon(actual)!=signatures[0]:
                    raise ValueError('six-pentagon direction profile mismatch')
                result[name]=('regular',c)
            else:
                for i,vec in enumerate(signatures,1):
                    masks=tuple(tuple(d for d in range(5) if m&(1<<d))
                                for m,n in enumerate(vec) for _ in range(n))
                    key=f'{name}-m{i:04}'
                    result[key]=('regular',replace(c,name=key,masks=masks))
        elif (c.j==6-2*c.b and all(len(p)==2 for p in c.multiple)
              and (c.b!=2 or len(set(c.multiple))==2)):
            profiles=square_profiles.solve(c)
            if binary and profiles!=from_groups[name]:
                raise ValueError(f'three-square signature mismatch for {name}')
            for i,profile in enumerate(profiles,1):
                key=f'{name}-m{i:04}'
                result[key]=('regular',replace(c,name=key,square_profile=profile))
        # Other coarse cases are covered by a square frame or by the K2,3 lemma.
    if binary: print('Rooted direction profiles agree.',flush=True)
    for h1 in range(4):
        for h2 in range(h1+1):
            if h1+h2>4: continue
            shapes=list(filtered(h1,h2))
            if binary:
                ref=independent_frames(h1,h2)
                if set(shapes)!=ref.keys() or any(overlap_cap(h1,h2,shape)!=ref[shape] for shape in shapes):
                    raise ValueError(f'square-frame enumeration mismatch for {h1},{h2}')
            for idx,shape in enumerate(shapes,1):
                result[f'frame-{h1}{h2}-{idx:04}']=('frame',(h1,h2,shape))
    if binary: print('Single-square frames agree.',flush=True)
    import double_square
    import audit_double
    for mode in (0,1,2):
        frames=list(double_square.cores(mode))
        if binary:
            independent=audit_double.alternative_cores(mode)
            if set(independent)!={(core[1],core[2]) for core in frames}:
                raise ValueError(f'double-square core mismatch for mode {mode}')
        for ci,core in enumerate(frames):
            profiles=sorted(double_square.shapes(core))
            if binary:
                info,sym=independent[core[1],core[2]]
                other=audit_double.alternative_shapes(info,sym)
                projected={audit_double.orbit(items,sym,cap) for items,cap in profiles}
                if projected!=other or len(projected)!=len(profiles):
                    raise ValueError(f'double-square profile mismatch: {mode}/{ci} '
                                     f'({len(profiles)}, {len(projected)}, {len(other)})')
            if binary: print(f'Double-square frames {mode}/{ci}: {len(profiles)}',flush=True)
            for idx,profile in enumerate(profiles,1):
                result[f'twosq-{mode}-{ci:02}-{idx:05}']=('double',(core,profile))
    import near129
    profiles=near129.profiles()
    if binary and profiles!=near129.independently(): raise ValueError('129-edge profile mismatch')
    for idx,profile in enumerate(profiles,1):
        result[f'near129-{idx:03}']=('near129',profile)
    import near128
    profiles=near128.profiles()
    if binary and profiles!=near128.independently(): raise ValueError('128-edge profile mismatch')
    for idx,profile in enumerate(profiles,1):
        result[f'near128-{idx:04}']=('near128',profile)
    expected={'free':4596,'square':193,'frame':1652,'twosq':10254,'near129':169,'near128':659}
    actual=Counter(name.split('-')[0] for name in result)
    if actual!=expected: raise ValueError(f'terminal family counts differ: {actual}')
    return result


def independent_frames(h1,h2):
    # Select the mixed-label vertices as an actual multiset. Solve for the
    # unpaired counts using the degree of each direction; iterate singles
    # of directions 0 and 2, rather than the two opposite-pair counts.
    from square_frame import maps
    result={}
    totals=(12-h1,12-h1,12-h2,12-h2)
    mixed=[m for m in range(16) if m&3 and m&12]
    sym=[p for p in maps if h1==h2 or p[3]==3]
    for size in range(9-2*(h1+h2)):
        for bag in combinations_with_replacement(mixed,size):
            vec=[0]*16
            for m in bag: vec[m]+=1
            costs=[sum(((m>>2) if i<2 else (m&3)).bit_count() for m in bag if m&(1<<i))
                   for i in range(4)]
            if max(costs,default=0)>4-h1-h2: continue
            left=[t-sum(bool(m&(1<<i)) for m in bag) for i,t in enumerate(totals)]
            for first in range(left[0]+1):
                vec[1]=first; vec[3]=left[0]-first; vec[2]=left[1]-vec[3]
                if vec[2]<0: continue
                for third in range(left[2]+1):
                    vec[4]=third; vec[12]=left[2]-third; vec[8]=left[3]-vec[12]
                    if vec[8]<0: continue
                    vec[0]=36-sum(vec[1:])
                    if vec[0]<0: continue
                    key=tuple(vec)
                    if any(tuple(vec[m] for m in p)<key for p in sym): continue
                    caps=[]
                    for i in range(4):
                        match=(h1,h2)[i//2]
                        relevant=(1<<i)|(1<<(i^1))
                        count=sum(v for m,v in enumerate(vec) if m&relevant==relevant)
                        best=-1
                        # g is the number of c-labeled neighbors of an
                        # unmatched child of the opposite core vertex.
                        for gs in combinations_with_replacement(range(5),3-match):
                            marked=count-sum(gs)
                            if not 0<=marked<=3*match: continue
                            loss=sum(6-(1+g)*(4-g) for g in gs)
                            for overlaps in range(5):
                                I=h1+h2+costs[i]+marked+overlaps
                                if I<=4 and loss<=12-5*I+sum(4-g for g in gs):
                                    best=max(best,overlaps)
                        caps.append(best)
                    if min(caps)<0: continue
                    good=True
                    for m,n in enumerate(vec):
                        if not n: continue
                        all_neighbors=0; disjoint_neighbors=0
                        for t,amount in enumerate(vec):
                            union=m|t
                            if union&3!=3 and union&12!=12: continue
                            if any(not caps[i] and m&t&(1<<i) for i in range(4)): continue
                            all_neighbors+=amount-int(m==t)
                            if not m&t: disjoint_neighbors+=amount-int(m==t)
                        required=5-m.bit_count()
                        if all_neighbors<required or n*(required-disjoint_neighbors)>2*sum(
                                caps[i] for i in range(4) if m&(1<<i)):
                            good=False;break
                    if good: result[key]=tuple(caps)
    return result


def encode(item,variant='base'):
    kind,case=item
    if kind=='near128':
        from near128 import encode as near_encode
        if variant!='base': raise ValueError(variant)
        return near_encode(case)
    if kind=='near129':
        from near129 import encode as near_encode
        if variant!='base': raise ValueError(variant)
        return near_encode(case)
    if kind=='regular':
        if variant!='base': raise ValueError(variant)
        return regular.encode(case)
    if kind=='double':
        if variant=='local':
            from local_square import relax
            core,profile=case
            if core[0] or any(core[1]) or any(core[2]): raise ValueError('nonempty boundary')
            return relax(profile,build=True,audit=True)
        if variant=='mixed-tag':
            from square_diagonals import witness
            return witness(*case)
        if variant not in ('base','anchored','noarc','global','quick'): raise ValueError(variant)
        from double_cnf import encode as double_encode
        return double_encode(*case,anchored=variant!='base',noarc=variant in ('noarc','global','quick'),global_cycles=variant=='global',quick=variant=='quick')
    if variant=='interior':
        from interior_cnf import encode as interior_encode
        assert case[:2]==(0,0)
        return interior_encode(case[2])
    from frame_cnf import encode as frame_encode
    opts=set(variant.split('-'))
    if opts-{'base','exact','cycle','hfirst','paths','matching','axis'}: raise ValueError(variant)
    return frame_encode(*case,exact='exact' in opts,
                        cycle_rule='cycle' in opts,matching='matching' in opts,
                        path_counts='paths' in opts,hfirst='hfirst' in opts,axis='axis' in opts)
