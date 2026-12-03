"""Two independent enumerations at a root with three two-parent children."""
from itertools import combinations, combinations_with_replacement, product, permutations
from collections import Counter
import regular
F=31
bits=(1,2,4,8,16)
pairs=tuple(i for i in range(32) if i.bit_count()==2)
perms=[tuple(sum(1<<p[j] for j in range(5) if i&(1<<j)) for i in range(32)) for p in permutations(range(5))]
dual=[(s,t) for s,t in combinations(pairs,2) if not s&t]
def solve(case):
    parents=tuple(sum(1<<i for i in s) for s in case.multiple)
    b=case.b; j=case.j
    d=[sum(bool(v&s) for s in parents) for v in bits]
    incidences=[t for t in product(range(j+1),repeat=5) if sum(t)==2*j]
    stabilizer=[p for p in perms if sorted(p[s] for s in parents)==sorted(parents)]
    answers=set()
    total=0
    for exc in range(-1,b):
        ways=[]
        for i,s in enumerate(parents):
            v=[b for b in bits if not b&s]
            ways.append([tuple(sorted(list(t) + ([0] if i==exc else []))) for t in combinations_with_replacement(v, 2 if i==exc else 3)])
        for fills in product(*ways):
            data=tuple(sorted(zip(parents,fills)))
            def map_data(p):
                return tuple(sorted((p[s],tuple(sorted(p[v] for v in vals))) for s,vals in data))
            mapped=[(map_data(p),p) for p in stabilizer]
            if any(key<data for key,p in mapped): continue
            sym=[p for key,p in mapped if key==data]
            q=Counter(F^(s|v) for s,vals in data for v in vals if v)
            special=parents[exc] if exc>=0 else 0
            for rr in dual if exc<0 else [()]:
                if any(tuple(sorted(p[s] for s in rr))<rr for p in sym): continue
                sym_rr=[p for p in sym if tuple(sorted(p[s] for s in rr))==rr]
                for inc in incidences:
                    target=[2*(d[i]+inc[i])+sum(q[s] for s in pairs if s&v)-int(bool(special&v))-sum(bool(s&v) for s in rr) for i,v in enumerate(bits)]
                    if min(target)<0 or sum(target)!=2*(10+b): continue
                    vals=[]
                    for s in pairs:
                        candidates=[]
                        for k in range(int(special==s),min(target[i] for i,v in enumerate(bits) if s&v)+1):
                            h=3*k+int(special==s)
                            double_l=h+rr.count(s)-q[s]
                            if double_l<2*q[s] or double_l%2: continue
                            l=double_l//2
                            if h>k*l or (k and l<3) or (special==s and l<4): continue
                            if l>rr.count(s) and k<2: continue
                            if q[s]>rr.count(s) and k<3: continue
                            # Sum of common-neighbor counts for pairs of L points.
                            # A right point gives choose(2,2) or choose(3,2);
                            # removing one incident RR edge saves at most 2 pairs.
                            if 2*(l+2*q[s]-2*rr.count(s))>k*(k-1+b): continue
                            # For pairs of R points the left degrees are all 3 or 4.
                            if 2*(3*k+3*int(special==s))>l*(l-1+b): continue
                            candidates.append((k,l))
                        if not candidates: break
                        vals.append(candidates)
                    if len(vals)<10: continue
                    lows=[sum(vs[0][0] for vs in vals[i:]) for i in range(11)]
                    def walk(i,remaining,klist):
                        if i==10:
                            if any(remaining): return
                            dic=dict(zip(pairs,klist))
                            key=tuple(klist)
                            if any(tuple(dic[p[s]] for s in pairs)<key for p in sym_rr): return
                            answers.add((data,rr,key))
                            return
                        s=pairs[i]
                        for k,l in vals[i]:
                            nxt=[x-(k if s&b else 0) for x,b in zip(remaining,bits)]
                            if min(nxt)<0 or sum(nxt)<2*lows[i+1]: break
                            walk(i+1,nxt,klist+[k])
                    walk(0,target,[])
    return sorted(answers)

def solve_by_groups(b=3):
    """Start with the complementary bipartite groups, then partition the nine tags."""
    names={}
    for c in regular.cases().values():
        if c.b==b and c.j==6-2*b and all(len(s)==2 for s in c.multiple):
            key=tuple(sorted(sum(1<<i for i in s) for s in c.multiple))
            names[key]=c.name
    out={n:set() for n in names.values()}
    all_parents=list(combinations_with_replacement(pairs,b))
    by_degrees={}
    for ps in all_parents:
        deg=tuple(sum(bool(s&v) for s in ps) for v in bits)
        by_degrees.setdefault(deg,[]).append(ps)

    def register(par, rows, rr, ks):
        key=tuple(sorted(par))
        if key not in map_cache:
            images=[(tuple(sorted(p[s] for s in par)),p) for p in perms]
            cand=[(key2,p) for key2,p in images if key2 in names]
            assert cand and len({key2 for key2,p in cand})==1
            map_cache[key]=(names[cand[0][0]],[p for key2,p in cand])
        name,renamings=map_cache[key]
        images=[]
        for p in renamings:
            data=tuple(sorted((p[s],tuple(sorted(p[v] for v in row))) for s,row in zip(par,rows)))
            edges=tuple(sorted(p[s] for s in rr))
            mapping={p[s]:k for s,k in zip(pairs,ks)}
            images.append((data,edges,tuple(mapping[s] for s in pairs)))
        out[name].add(min(images))

    map_cache={}
    def label(par, units, rr, ks):
        choices=[]
        for m in units:
            if m<0:
                opts=[(i,0) for i,s in enumerate(par) if s==-m]
            else:
                opts=[(i,m^s) for i,s in enumerate(par) if (s&m)==s]
            if not opts: return
            choices.append(opts)
        choices.sort(key=len)
        rows=[[] for _ in range(b)]
        def fill(index):
            if index==len(units):
                register(par,rows,rr,ks)
                return
            # Equal mask tokens may be distributed in nondecreasing owner order.
            for owner,v in choices[index]:
                if len(rows[owner])<3 and (index==0 or choices[index]!=choices[index-1] or owner>=owners[-1]):
                    rows[owner].append(v); owners.append(owner)
                    fill(index+1)
                    owners.pop(); rows[owner].pop()
        owners=[]
        fill(0)

    for special,rr in ((0,(3,12)),(3,())):
        allowed=[]
        for s in pairs:
            cur=[]
            flag=int(s==special); rex=int(s in rr)
            for l in range(17):
                for k in range(flag,11+b):
                    for q in range(min(l,3*b)+1):
                        lh=3*k+flag
                        if 2*l+q != lh+rex: continue
                        if lh>k*l or (k and l<3) or (flag and l<4): continue
                        if (l>rex and k<2) or (q>rex and k<3): continue
                        if l+2*q-2*rex > k*(k-1+b)//2: continue
                        if 3*(k+flag)>l*(l-1+b)//2: continue
                        cur.append((k,l,q))
            allowed.append(cur)
        def assemble(i,nl,nr,ks,ls,qs):
            if i==10:
                if nl!=10+b or nr!=16: return
                deg=tuple(sum(l-k for s,k,l in zip(pairs,ks,ls) if s&b) for b in bits)
                ps=[par for ds,arr in by_degrees.items()
                    if all(0<=x-y<=6-2*b for x,y in zip(deg,ds)) for par in arr]
                if not ps: return
                tokens=[F^s for s,q in zip(pairs,qs) for _ in range(q)]
                if special: tokens.append(-special)
                for par in ps: label(par,tokens,rr,ks)
                return
            for k,l,q in allowed[i]:
                if nl+k<=10+b and nr+l<=16:
                    assemble(i+1,nl+k,nr+l,ks+[k],ls+[l],qs+[q])
        assemble(0,0,0,[],[],[])
    return {n:sorted(v) for n,v in out.items()}
