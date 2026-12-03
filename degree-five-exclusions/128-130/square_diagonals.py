"""Consequences of the independently excluded nonempty boundary cores."""
from regular import CNF


def mixed_tag(profile):
    items,_=profile
    for t,n in items:
        if n and any(t[i]==2 and any(t[2:] if i<2 else t[:2]) for i in range(4)):
            return True
    return False


def witness(core,profile):
    matching,left,right,*_=core
    if matching or any(left) or any(right) or not mixed_tag(profile):
        raise ValueError('expected a mixed double tag in the empty boundary core')
    # A tagged vertex y opposite i in its second square must receive its
    # j-label from one of three W_j. Every such edge completes a 3-step
    # path i--j--w--y between the diagonals, forbidden by the earlier cases.
    cnf=CNF()
    edges=[cnf.var() for _ in range(3)]
    cnf.add(*edges)
    for edge in edges:cnf.add(-edge)
    return cnf
