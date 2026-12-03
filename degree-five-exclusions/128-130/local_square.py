"""A graph relaxation on the possible neighbor-label multisets of one vertex."""
from itertools import combinations, combinations_with_replacement, product
from regular import CNF,neg


def multisets(candidates,degree,counts,own,alternative):
    if alternative:
        def visit(pos,left,seq):
            if left==0:
                yield seq;return
            if pos==len(candidates):return
            t=candidates[pos]
            for n in range(min(left,counts[t]-(t==own))+1):
                yield from visit(pos+1,left-n,seq+(t,)*n)
        yield from visit(0,degree,())
    else:
        for seq in combinations_with_replacement(candidates,degree):
            if all(seq.count(t)<=counts[t]-(t==own) for t in set(seq)):yield seq


def data(profile,alternative=False):
    items,caps=profile;tags=[t for t,n in items];counts=[n for t,n in items]
    B=[1+sum(n for t,n in items if t[i]==2) for i in range(4)]
    R=[]
    for i in range(4):
        eta=sum(n*sum(t[2:] if i<2 else t[:2]) for t,n in items if t[i])
        dual=sum(n*t[i^1] for t,n in items if t[i]);marked=sum(n*t[i^1] for t,n in items if t[i]==2)
        bins=[sum((k-1)**2+(k-1)*tag for k,tag in zip(g,r)) for g in product(range(5),repeat=3)
              if sum(g)==dual for r in product(range(2),repeat=3) if sum(r)==marked and all(a<=b for a,b in zip(r,g))]
        R.append(2*(31-10*B[i]-5*eta-min(bins,default=1000)))
    options=[]
    for j,t in enumerate(tags):
        cand=[]
        for k,u in enumerate(tags):
            if not ((t[0]+u[0] and t[1]+u[1]) or (t[2]+u[2] and t[3]+u[3])):continue
            if any(t[i] and u[i] and (caps[i]==0 or t[i]==2 or u[i]==2) for i in range(4)):continue
            cand.append(k)
        opts=[]
        for near in multisets(cand,5-sum(t),counts,j,alternative):
            mult=tuple(sum(tags[k][i] for k in near) for i in range(4))
            if sum(max(0,p+t[i]-3) for i,p in enumerate(mult))+t.count(2)>2:continue
            w=[];loss=[];good=True
            for i in range(4):
                q=sum(bool(tags[k][i]) for k in near)
                if t[i]:
                    if q>caps[i]:good=False;break
                    w.append(0);loss.append(5*q)
                else:
                    a=sum(t[2:] if i<2 else t[:2])+q;Q=mult[i]-q
                    if not 1<=a<=5:good=False;break
                    w.append(a+Q);loss.append(2*(6-a*(5-a)+(a-2)*Q))
            if good and all(x<=r for x,r in zip(loss,R)):opts.append((near,mult,tuple(w),tuple(loss)))
        options.append(sorted(opts))
    return tags,counts,R,options


def compatible(p,q,missing):
    return all(p[1][i]+q[1][i]>=3 and p[2][i]+q[2][i]>=5 for i in missing)


def relax(profile,build=False,audit=False):
    reason=relax(profile) if build else None
    if build and not reason: raise ValueError('no local refutation found')
    tags,counts,R,options=data(profile)
    if audit and (tags,counts,R,options)!=data(profile,True):raise ValueError('local multiset enumeration mismatch')
    c=CNF() if build else None
    if build:
        present=[[c.var() for p in group] for group in options]
        for row in present:c.add(*row)
    if not build and any(not row for row in options):return ('empty',)
    if build and reason==('empty',):return c
    supports=[];costs=[];cache={}
    masks=[tuple(i for i in range(4) if sub&(1<<i)) for sub in range(1,16)]
    for j,(t,group) in enumerate(zip(tags,options)):
        need=[];rowcost=[]
        for index,p in enumerate(group):
            checks={};cost=list(p[3]);dead=False
            for k in set(p[0]):
                missing=[i for i in range(4) if not t[i] and not tags[k][i]]
                signature=(j,k,tuple((p[1][i],p[2][i]) for i in missing))
                if signature not in cache:
                    cache[signature]=[n for n,q in enumerate(options[k]) if j in q[0] and compatible(p,q,missing)]
                valid=cache[signature]
                checks[k]=valid
                if build:c.add(-present[j][index],*(present[k][n] for n in valid))
                if not valid:dead=True;continue
                for i in missing:
                    cost[i]+=p[0].count(k)*min(p[2][i]+options[k][n][2][i]-5 for n in valid)
            need.append(checks);rowcost.append(tuple(cost))
        supports.append(need);costs.append(rowcost)
    if not build:
        active=[set(range(len(row))) for row in options]
        while True:
            keep=[{n for n in row if all(not active[k].isdisjoint(v) for k,v in supports[j][n].items())}
                  for j,row in enumerate(active)]
            if any(not row for row in keep):return ('arc',)
            if active==keep:break
            active=keep
    else:active=[range(len(row)) for row in options]
    if build and reason==('arc',):return c
    for dirs in masks:
        if build and reason!=('budget',dirs): continue
        limit=sum(R[i] for i in dirs);terms=[];floor=0
        for j,row in enumerate(active):
            values=[sum(costs[j][n][i] for i in dirs) for n in row]
            if not values:continue
            low=min(values);floor+=counts[j]*low
            if build:
                last=low
                for val in sorted(set(values)-{low}):
                    paid=c.var();c.add(paid,*(present[j][n] for n,v in zip(row,values) if v<val))
                    terms.extend([paid]*((val-last)*counts[j]));last=val
        if build:c.bound(terms,limit-floor)
        elif floor>limit:return ('budget',dirs)
    for j,k in ((j,k) for j in range(len(tags)) for k in range(len(tags)) if j!=k):
        if build and reason!=('balance',j,k):continue
        left=[options[j][n][0].count(k) for n in active[j]];right=[options[k][n][0].count(j) for n in active[k]]
        if not left or not right:continue
        if not build:
            if counts[j]*min(left)>counts[k]*max(right):return ('balance',j,k)
        else:
            for a in set(left):
                b=(counts[j]*a-1)//counts[k]
                c.add(*(present[j][n] for n,t in zip(active[j],left) if t<a),
                      *(present[k][n] for n,t in zip(active[k],right) if t>b))
    return c if build else False
