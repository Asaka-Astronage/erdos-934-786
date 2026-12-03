from gq import incidence
n,m,E=incidence(3); N=n+m; Es=set(E)
ptl={}; lpt={}
for p,l in E: ptl.setdefault(p,set()).add(l); lpt.setdefault(l,set()).add(p)
M=n  # first line
P=sorted(lpt[M])[:2]
L=[sorted(ptl[p]-{M})[0] for p in P]
D=set(zip(P,L))
E3=[e for e in E if e not in D]+[(x,N) for x in P+L]
with open("graph162_d4.txt","w") as f:
    f.write(f"# h4 Delta=4: W(3) incidence graph (points 0..39, lines 40..79) minus incidences {sorted(D)}, new vertex {N} joined to {P+L}; M={M}\n")
    for a,b in E3: f.write(f"{a} {b}\n")
print(len(E3), N+1)
