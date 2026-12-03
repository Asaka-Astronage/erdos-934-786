# Local modifications of generalized polygons and lower bounds for Erdős problem #934

Working manuscript

**Abstract.** We modify the incidence graph of a generalized \(n\)-gon by replacing \(k\) incidences with \(2k\) edges through a single new vertex. The resulting line graph has diameter at most \(n\), and the edge count increases by \(k\). This gives \(h_3(5)\ge108\), \(h_4(4)\ge163\), \(h_4(5)\ge428\), and \(h_6(4)\ge1459\). Replacements using several vertices give further lower bounds from configurations in projective planes and from subgraphs of generalized quadrangles.

## 1. Introduction

For positive integers \(t,\Delta\), we use the convention of KMP, equation (1.1),
$$
h_t(\Delta)-1
  =\max\bigl\{|E(G)|\,:\, G\text{ finite and simple},       \Delta(G)\le\Delta, L(G)^t\text{ complete}\bigr\}.
$$
The power \(L(G)^t\) joins distinct vertices of the line graph at distance at most \(t\). Equivalently, \(h_t(\Delta)\) is the least threshold such that every graph with **at least** that many edges and maximum degree at most \(\Delta\) has two edges at endpoint distance at least \(t\). For edges \(e,f\), write
$$
d_G(e,f)=\min_{x\in e, y\in f}\operatorname{dist}_G(x,y).
$$
For distinct edges their line-graph distance is \(1+d_G(e,f)\). We call a graph \(t\)-admissible when every two edges have endpoint distance at most \(t-1\). [KMP, §1.2][kmp]

CCJK conjectured \(h_3(\Delta)\le\Delta^3-\Delta^2+\Delta+2\), with equality when \(\Delta-1\) is a prime power. Their examples for \(t\in\{3,4,6\}\) start from the incidence graph \(\Gamma\) of a projective plane, symplectic quadrangle, or split Cayley hexagon, respectively. Subdividing one edge gives a \(t\)-admissible graph with \(|E(\Gamma)|+1\) edges and hence a threshold lower bound of \(|E(\Gamma)|+2\). For projective planes CCJK also describe a multigraph with \(|E(\Gamma)|+\lfloor\Delta/2\rfloor\) edges. [CCJK, Conjecture 1 and discussion after Theorem 10][ccjk]

KMP disproved CCJK's conjecture at \(\Delta=4\) using the odd graph \(O_4\) and at \(\Delta=15\) using the truncated Witt graph. Their product construction \(G[H,Q]\) yields
$$
\liminf_{\Delta\to\infty}\frac{h_3(\Delta)}{\Delta^3}\ge\frac{253}{225},
$$
which also disproves the proposed asymptotic upper bound \(h_3(\Delta)\le(1+o(1))\Delta^3\). The local modification below gives counterexamples at every degree \(\Delta=q+1\) with \(q\ge4\) for which a projective plane of order \(q\) exists. We are not aware of an earlier treatment of the common-line modification with \(k\ge2\). [KMP, Theorem 1.11 and §3][kmp]

## 2. One new vertex

**Theorem G1(n).** Let \(\Gamma\) be the point–line incidence graph of a finite generalized \(n\)-gon, \(n\ge3\), so \(\Gamma\) is bipartite with girth \(2n\) and diameter \(n\). Fix a line \(M\), distinct points \(p_1,\ldots,p_k\) on \(M\), and a line \(L_i\ne M\) through each \(p_i\). Delete \(D=\{p_iL_i:1\le i\le k\}\) and add one vertex \(w\) adjacent to all endpoints of \(D\). The resulting graph \(G\) is \(n\)-admissible. Old degrees are preserved, \(w\) has degree \(2k\), and \(|E(G)|=|E(\Gamma)|+k\). The dual statement follows by interchanging points and lines.

*Proof.* Take \(k\ge1\), since the unmodified graph is \(n\)-admissible by the parity argument below. If \(L_i=L_j\) for \(i\ne j\), the two points and the lines \(M,L_i\) form a 4-cycle. Thus \(D\) is a matching and its endpoint set \(S\) has size \(2k\). Each endpoint loses one edge and gains one, and the count follows.

For a vertex of \(\Gamma\) and an edge of \(\Gamma\), the distances to the two endpoints have opposite parity and are at most \(n\). Their minimum is at most \(n-1\). In particular \(d_\Gamma(e,f)\le n-1\) for any two edges. Call edges *opposite* if this minimum is \(n-1\). For opposite \(e,f\), exactly two endpoint pairs have distance \(n-1\) and these pairs match the endpoints of \(e\) bijectively with those of \(f\). Indeed, for every endpoint of either edge the two distances are \(n-1\) and \(n\). The path of length \(n-1\) for each matched pair is unique, since two distinct such paths would contain a cycle of length at most \(2n-2\). Neither path uses \(e\) or \(f\), as using one would yield a shorter connection between the edges. Joining the paths with \(e,f\) gives a cyclically nonbacktracking closed walk of length \(2n\). Such a walk contains a cycle, and the girth forces it to be a simple \(2n\)-cycle \(C\). In particular \(e,f\) occupy opposite edge positions on \(C\), and \(C\) is unique by uniqueness of the two paths.

Two new edges meet at \(w\). For a new edge \(wx\) and a surviving edge \(f\), choose an old path of length at most \(n-1\) from \(x\) to an endpoint of \(f\) using parity. If it uses a deleted edge, start at \(w\), go to the vertex immediately after the last deleted edge, and use the remaining suffix. This vertex belongs to \(S\), and the resulting walk has length at most the length of the old path. A path with no deletion can be used as it stands.

For two surviving edges \(e,f\) with \(d_\Gamma(e,f)\le n-2\), take a shortest connection. If it meets \(D\), replace the segment from the start of its first deleted edge to the end of its last deleted edge by two edges through \(w\). This adds at most one to its length.

Now let \(e,f\) be opposite. If either of the two length-\(n-1\) paths survives, it suffices. Otherwise select a deleted edge \(p_iL_i\) on one and \(p_jL_j\) on the other. The shorter arc of \(C\) between \(p_i,p_j\) has length at most \(n\). Unless it equals \(p_i-M-p_j\), its union with that length-two path contains a cycle of length at most \(n+2<2n\). Consequently \(C\) contains the consecutive segment \(L_i-p_i-M-p_j-L_j\). Applying the same argument to \(p_i\) and any third point endpoint of a deleted edge on \(C\) would give \(M\) a third neighbor on \(C\). Hence these two are the only deleted edges of \(C\).

The two ends of the four-edge segment lie on different paths of \(C-\{e,f\}\). Thus one of its two middle edges is \(e\) or \(f\). The middle edges are consecutive, so they cannot both be occupied by the opposite pair. By choosing the direction and interchanging the names of the edges if necessary, write \(e=p_iM\). Number the cyclic edges starting with \(e\) at position \(0\) in the direction \(p_i\to M\). The deleted edges are at positions \(-1\) and \(2\), and \(f\) is at position \(n\). Use \(p_i-w-L_j\), then follow the \(n-3\) surviving edges at positions \(3,\ldots,n-1\) to the near endpoint of \(f\). This walk has length \(n-1\), including when \(n=3\) and its final segment is empty. This proves the theorem. \(\square\)

For \(n=3\), G1 uses a matching that contains every incidence among its chosen endpoints. The projective-plane argument in §3.1 applies to any such matching, including choices away from a common line. For \(n=4\), all deleted edges have endpoint distance at most two via \(M\), and the induced-incidence condition holds because each \(L_i\) meets \(M\) at \(p_i\). This gives the same construction as the \(r=1\) case of Lemma Q below.

**Corollary.** In an equal-order generalized \(n\)-gon of order \((q,q)\) for \(n=3,4,6\), take \(k=\lfloor(q+1)/2\rfloor\). Every old degree is \(q+1\), and
$$
h_n(q+1)\ge |E(\Gamma)|+\leftlfloor\frac{q+1}{2}\right\rfloor+1.
$$
The base edge counts are \(B_n(q)=(q+1)\sum_{j=0}^{n-1}q^j\). To see the count, grow nonbacktracking walks of length at most \(n-1\) from each endpoint of a fixed edge, excluding that edge as a first step. The girth guarantees no repeated vertex within either tree and no intersection between the two trees, since a collision would produce a cycle of length at most \(2n-1\). The diameter and parity ensure every vertex belongs to a tree, since it has distance at most \(n-1\) from one root and a shortest path to a nearest root avoids the fixed edge. Thus there are \(2\sum_{j=0}^{n-1}q^j\) vertices of degree \(q+1\).

At \(q=4\) the plane has \(105\) incidences, so \(k=2\) gives \(h_3(5)\ge108\). The quadrangles \(W(3),W(4)\) have \(160,425\) incidences and give \(h_4(4)\ge163\) and \(h_4(5)\ge428\). The split Cayley hexagon \(H(3)\) has \(1456\) incidences and gives \(h_6(4)\ge1459\). For the plane \(B_3(q)=\Delta^3-\Delta^2+\Delta\) with \(\Delta=q+1\). Since \(\lfloor\Delta/2\rfloor\ge2\) for \(\Delta\ge4\), the lower bound strictly exceeds the conjectured upper bound of CCJK for every plane order \(q\ge3\); for \(\Delta=4\) the odd graph \(O_4\) of KMP is much stronger, so the new cases are \(q\ge4\).

For the Ree–Tits octagon of order \((2,4)\), the number of points is \((1+2)(1+8+8^2+8^3)=1755\) by the same two-root count with alternating branching factors 2 and 4. Each point lies on five lines, so the incidence count is \(8775\), and G1(8) with \(k=2\) gives \(h_8(5)\ge8778\). This is a proof-based claim without a computational graph check.

## 3. Several new vertices

### 3.1. Projective planes

**Lemma 2.** In a projective plane, let \(A\) be a point set and \(S\) a line set. Delete the set \(D\) of all incidences between \(A\) and \(S\), and add \(r\ge1\) new vertices independently, each adjacent to every vertex of \(A\cup S\). The new graph is \(3\)-admissible. If each vertex in \(A\cup S\) has degree \(r\) in \(D\), old degrees are preserved, the new degrees are \(|A|+|S|\), and the increment is \(r(|A|+|S|)-|D|\).

*Proof.* A new edge \(wz\) can be compared to an old edge using its endpoint \(v\) of the same type as \(z\). If \(z=v\) they share an endpoint. Otherwise the original unique two-edge path is \(z-u-v\). If \(uv\) was deleted, use \(w-v\). If only \(zu\) was deleted, use \(w-u-v\). If both incidences survive, use the original path. Two new edges have endpoint distance at most one since each new vertex is adjacent to the old endpoint of the other edge.

For two old edges, use the two-edge path between their point endpoints or the two-edge path between their line endpoints, with a shared endpoint giving distance zero. If both paths are broken, a deleted edge on each gives a point endpoint in \(A\) and a line endpoint in \(S\), respectively. These endpoints belong to different old edges since all incidences between \(A\) and \(S\) were deleted. They are at distance at most two through any new vertex. The count comes from replacing \(|D|\) incidences by \(r(|A|+|S|)\) edges. \(\square\)

**Lemma 2′.** An *exactly embedded \((m_r)\) configuration* has \(m\) points and \(m\) lines with exactly \(r\) incidences at each selected point and line, counting every incidence among the selected vertices. For \(r\ge1\) and \(2m\le q+1\) in a plane of order \(q\), Lemma 2 gives
$$
h_3(q+1)\ge B_3(q)+rm+1 .
$$
Indeed \(|D|=rm\), and each new vertex has degree \(2m\).

**Theorem 2 (ordinary polygons).** Let \(q\ge5\) be a prime power, and let \(m=\lfloor(q+1)/2\rfloor\). Choose \(m\) points of a nondegenerate conic in \(PG(2,q)\), in cyclic order of choice, and use the lines joining consecutive points, including the last and first. The conic has \(q+1\) points with no three collinear, so the \(m\) lines are distinct and these incidences give an exact \((m_2)\) configuration. Hence \(h_3(q+1)\ge B_3(q)+2m+1\).

**Theorem 3 (subplanes).** For \(q=s^d\) with \(s\) a prime power, \(d\ge2\), and \(2(s^2+s+1)\le q+1\), take the subfield copy of \(PG(2,s)\) in \(PG(2,q)\). The incidence relation on the chosen coordinates is preserved by the field inclusion. This gives \(m=s^2+s+1, r=s+1\), and
$$
h_3(q+1)\ge B_3(q)+(s+1)(s^2+s+1)+1 .
$$
For example the subplane alone gives \(h_3(17)\ge4663\).

**Theorem 4 (cubics).** Put \(M_0=\lfloor(q+1)/2\rfloor\). For prime powers \(q\ge29\), there is an exactly embedded \((m_3)\) configuration with \(M_0-5\le m\le M_0\), giving
$$
h_3(q+1)\ge B_3(q)+3M_0-14 .
$$
For \(q=23,25,27\), finite certificates found by SAT give \(m=M_0\). The separate computations for \(q=16,17,19\) used direct incidence searches in the full plane and give \(m=8,9,10\), respectively.

For the general construction, let \(\ell\) be the largest odd integer with \(3\ell\le M_0\), and set \(k=(\ell-1)/2\). If \(g\) generates \(\mathbb F_q^\times\), assign to the exponent \(a\) the nodal cubic point \([u:u^2:u^3-1]\), where \(u=g^a\). Substitution in a line equation \(\alpha X+\beta Y+\gamma Z=0\) gives \(\gamma u^3+\beta u^2+\alpha u-\gamma=0\). Thus no line contains more than three such points, and three distinct exponents give collinear points exactly when their sum is zero modulo \(q-1\), by the product of the three roots and its converse.

Take \(I=[-k,k]\cap\mathbb Z\) and the three disjoint exponent blocks \(I-\ell,I,I+\ell\). Their union has length \(3\ell\le q-1\) and so has distinct residues. For each \(x\in I\), let \(y\) be the representative in \(I\) of \(x+k\bmod\ell\), and let \(z=-x-y\). The values of \(x+y\) for \(x\le0\) and \(x>0\) run through \(-k,-k+2,\ldots,k\) and \(1-k,3-k,\ldots,k-1\), respectively. Hence each of the three columns \(x,y,z\) runs through \(I\). Sort each row's multiset, swapping the last two entries on its second occurrence. A multiset with two distinct values occurs at most once, since the ordered pair \((x,y)\) must have difference \(k\bmod\ell\). A multiset of three distinct values occurs at most twice, since translation by \(k\) is a single cycle of length \(\ell\ge5\) and induces at most two directed edges on any three values. Once this order has been chosen, take the three cyclic rotations of each row and shift the first entry by \(-\ell\) and the third by \(+\ell\). A row has at least two different values, so its rotations are distinct. The swap on a second occurrence uses the other cyclic order of three distinct values and prevents duplication. Every shifted triple sums to zero, and each exponent appears in three triples because the original three columns were permutations. The corresponding lines have precisely the three specified points each. This yields \(m=3\ell\).

For \(q=23,25,27\), the certificate triples instead use distinct parameters on \(y=x^3\). A nonvertical line meets the affine cubic at roots of \(X^3-aX-b\), so three parameters are collinear exactly when they sum to zero. A vertical line has only one parameter. The saved triples have sum zero, are distinct, and use each label three times, so checking the certificates requires only finite-field arithmetic.

**Theorem 5 (subfield grids).** Let \(q=s^d\), \(d\ge2\), and \(K=\mathbb F_s\subset\mathbb F_q\). Choose \(r\)-element sets \(X,D_0\subseteq K\), and let \(U\) be a union of \(b\) additive cosets of \(K\). Use the affine points \(X\times U\) and the lines \(y=ax+c\) for \(a\in D_0, c\in U\). Each line has one selected point for every \(x\in X\), since \(ax\in K\). Each point has the unique intercept \(c=y-ax\in U\) for every \(a\in D_0\). This is an exact \((m_r)\) configuration with \(m=brs\). When \(2brs\le q+1\), the increment is \(br^2s\). For \(q=s^2\) and \(s\ge8\), take \(b=1\), \(r=\lfloor M_0/s\rfloor\). The increment is asymptotic to \(q^{3/2}/4\).

### 3.2. Generalized quadrangles

**Lemma Q.** Let \(D\) be a set of incidences in a generalized quadrangle, and \(S\) its endpoint set. Assume the following conditions.

1. Every incidence between vertices of \(S\) belongs to \(D\).
2. If two edges of \(D\) are opposite in the original incidence graph, all edges of their unique 8-cycle belong to \(D\).

After deleting \(D\), add \(r\ge1\) independent vertices each adjacent to all of \(S\). The graph is \(4\)-admissible. If \(D\) is \(r\)-regular on \(S\), old degrees are preserved, the new degrees are \(|S|\), and the edge increment is \(r|S|/2\).

*Proof.* The new–new, new–old and old–old pairs of original endpoint distance at most two can be handled using the same path arguments as in G1(4), with any one new vertex for an old–old connection. For new–new pairs the old endpoint of either edge is adjacent to the new endpoint of the other.

For opposite surviving edges \(e,f\), consider the two length-three paths on their unique 8-cycle, both oriented from \(e\) to \(f\). Assume both are cut. If neither edge meets \(S\), only the middle edge of each path can be deleted. These middle edges are opposite, so condition 2 would delete the entire cycle, including \(e,f\). If both surviving edges meet \(S\), join their \(S\)-endpoints through a new vertex. If only \(e\) meets \(S\), then condition 1 ensures its other endpoint lies outside \(S\). On the path from that endpoint the middle edge must be deleted, and the final edge joins \(S\) to an endpoint of \(f\). Prepend a two-edge walk through a new vertex from the endpoint of \(e\) in \(S\). This gives length three. The degree and edge count follow from \(|D|=r|S|/2\) in the regular case. \(\square\)

**Quadrangle corollary.** Take \(D\) to be an 8-cycle, the incidence graph of an ordinary quadrangle. Girth eight rules out chords. Two edges of the cycle that are opposite in the ambient graph must be opposite on the cycle as well, so the uniqueness of their 8-cycle gives condition 2. With \(r=2\) this adds eight edges, and for prime powers \(q\ge7\) it gives \(h_4(q+1)\ge B_4(q)+9\).

**Subquadrangle corollary.** For a subquadrangle of order ((s',s')) in a quadrangle of order \((q,q)\), take all subquadrangle incidences as \(D\). An extra ambient incidence between selected vertices would close a length-three path in the subquadrangle into a 4-cycle. Moreover, two deleted edges opposite in the ambient graph are opposite in the subquadrangle, where endpoint distances between edges are also at most three. Their 8-cycle is therefore contained in the subquadrangle, by ambient uniqueness. With \(r=s'+1\), if \(2(s'+1)(s'^2+1)\le q+1\), this gives
$$
h_4(q+1)\ge B_4(q)+(s'+1)^2(s'^2+1)+1.
$$
For example, the subquadrangle \(W(2)\subset W(32)\) gives \(h_4(33)\ge B_4(32)+46\). This is a proof-based claim without a computational graph check.

**The ordinary polygon extension is false in general.** In the symplectic quadrangle \(W(11)\), use the alternating form \(B(x,y)=x_1y_3+x_2y_4-x_3y_1-x_4y_2\). The five points
$$
a=(1,2,10,2),quad b=(1,1,10,1),quad c=(1,3,6,7),quad
d=(1,7,3,10),quad e=(1,8,1,7)
$$
in that order have zero pairing for consecutive pairs and nonzero pairing otherwise. They define a pentagon using their consecutive spans \(\ell_{ab},\ldots,\ell_{ea}\). Delete its ten incidences and attach two new vertices to the ten endpoints. Write \(u=(1,4,8,5)\), \(v=(1,6,10,6)\), \(U=\langle a,u\rangle\), and \(V=\langle d,v\rangle\). The coordinates give the 8-cycle \(a-\ell_{ab}-v-V-d-\ell_{cd}-u-U-a\). The opposite surviving edges \(uU,vV\) have only two old connections of length at most three, both cut by the deletion. These paths are \(U-a-\ell_{ab}-v\) and \(V-d-\ell_{cd}-u\), by the opposite-edge argument in §2. Their four endpoints lie outside the pentagon, so a path via a new vertex needs at least four steps. The new graph fails \(4\)-admissibility. The reported computation finds five failing edge pairs in this example.[^pent]

## 4. Computations and formal verification

Computer-assisted. Proofs checked in Lean where stated.

The Lean files establish the following declarations. The threshold statements use the formal-conjectures definition \(\texttt{Erdos934.h}\).

| Declaration | Conclusion | File |
|---|---|---|
| \(\texttt{h\_three\_five\_ge}\) | \(108\le h_3(5)\) | [H35_formal_conjectures.lean][h35lean] |
| \(\texttt{h\_three\_six\_ge}\) | \(193\le h_3(6)\) | [G192_formal_conjectures.lean][h36lean] |
| \(\texttt{h\_four\_four\_ge}\) | \(163\le h_4(4)\) | [H44_formal_conjectures.lean][h44lean] |
| \(\texttt{h\_four\_five\_ge}\) | \(428\le h_4(5)\) | [H45_formal_conjectures.lean][h45lean] |
| \(\texttt{h\_six\_four\_ge}\) | \(1459\le h_6(4)\) | RESULTS/e934_h4_gq/lean/H64_formal_conjectures.lean |
| \(\texttt{Lemma2.lineGraph\_ediam\_le\_three}\) | The graph in Lemma 2 has line-graph extended diameter at most three | [Lemma2.lean][lemma2lean] |

The recorded Lean axiom dependencies are \(\texttt{propext}\), \(\texttt{Classical.choice}\), and \(\texttt{Quot.sound}\). The general projective-plane declaration handles arbitrary selected point and line sets and a nonempty type of added vertices. The degree and edge counts in Lemma 2, as well as the existence proofs for the configurations, are given separately above. The formal witness for \(h_3(5)\) is the original 43-vertex, 107-edge graph from a SAT search. It deletes three incidences and adds five edges at the new vertex. The \(k=2\) construction of G1(3) attains the same edge count with a degree-four new vertex.[^planar-checks]

Independent checks in the records use vertex distances or breadth-first search in the line graph. For \(t=3\), they include BFS and Floyd–Warshall checks on the 107-edge example, an independent check on the 192-edge example, and tests of the projective-plane family. For \(t=4\), independent C++ checks accepted 252 modifications across \(W(q)\) and \(Q(4,q)\), and Python line-graph BFS checked both the 162- and 427-edge witnesses. For \(t=6\), the explicit 729-vertex, 1458-edge graph has degree four and line-graph diameter six by exact computation. Two C++ checks and an independent Python check are recorded. The hexagon witness is also checked in Lean (\(\texttt{h\_six\_four\_ge}\)) and follows from G1(6). The cubic and subfield constructions were checked by finite-field incidence tests, with graph checks for selected parameters. The subquadrangle and octagon examples have no computational graph check.[^planar-checks][^gq-checks][^hex-checks]

The following are **solver verdicts** from restricted searches. The number of edges is the target edge count in a modified witness. An unresolved run gives no exclusion.

| Starting graph and search restriction | Target and outcome |
|---|---|
| \(PG(2,4)\), one new vertex | 107 edges SAT and 108 UNSAT. The latter also follows from \(|V|=43\) and maximum degree five. |
| \(PG(2,4)\), two or three new vertices | No 108-edge example: exhaustive orbit enumeration over all deletion sets (two new vertices: Kissat also returns UNSAT in a 12-hour run; three new vertices: orbit enumeration only). Computational records without proof certificates. |
| \(PG(2,4)\), Singer subgroup invariance | 108 edges with three new vertices and 112 with seven new vertices UNSAT in the respective restricted searches. |
| \(W(3)\), one new vertex | 162 edges SAT and 163 UNSAT. |
| \(W(3)\), two new vertices | 163 and 164 edges UNSAT in the latest recorded verdicts. |
| \(W(3)\), three new vertices | Targets 163–165 remained unresolved in the record. |

These verdicts concern the stated neighborhoods and symmetry restrictions.[^sat]

## 5. Comparison of lower bounds

All entries are lower bounds on the threshold \(h_t(\Delta)\), so each is one more than a witness edge count. Each column uses the degree budget \(\Delta(G)\le\Delta\). For \(t=3\) we include every budget from 3 to 20. Bounds from smaller degrees carry forward. The product column evaluates KMP's Lemma 3.3 for \(H=O_4,W\), where \(W\) is the truncated Witt graph, and every prime power \(Q\) with \(\Delta(H)(Q+1)\le\Delta\). The two individual seed bounds are shown separately. The product from \(K_2\) gives \(B_3(Q)+1\), already covered by the subdivision column. For \(t=4,6\), we list the budgets \(\Delta=q+1\) with \(q\) a prime power in the same range. The tables compare the named constructions.

| Δ | CCJK subdivision [^ccjk-table] | KMP product [^product] | O₄ [^odd] | Truncated Witt [^witt] | This note [^plane-table] |
|---:|---:|---:|---:|---:|---:|
| 3 | 23 | — | — | — | 23 |
| 4 | 54 | — | 71 | — | 55 |
| 5 | 107 | — | 71 | — | 108 |
| 6 | 188 | — | 71 | — | 193 |
| 7 | 188 | — | 71 | — | 193 |
| 8 | 458 | — | 71 | — | 465 |
| 9 | 659 | — | 71 | — | 666 |
| 10 | 912 | — | 71 | — | 921 |
| 11 | 912 | — | 71 | — | 921 |
| 12 | 1598 | 1471 | 71 | — | 1609 |
| 13 | 1598 | 1471 | 71 | — | 1609 |
| 14 | 2564 | 1471 | 71 | — | 2577 |
| 15 | 2564 | 1471 | 71 | 3796 | 2577 |
| 16 | 2564 | 3641 | 71 | 3796 | 2577 |
| 17 | 4643 | 3641 | 71 | 3796 | 4666 |
| 18 | 5528 | 3641 | 71 | 3796 | 5554 |
| 19 | 5528 | 3641 | 71 | 3796 | 5554 |
| 20 | 7622 | 7351 | 71 | 3796 | 7651 |

| Δ | CCJK subdivision, t = 4 [^ccjk-table] | This note, t = 4 [^gq-table] | CCJK subdivision, t = 6 [^ccjk-table] | This note, t = 6 [^hex-table] |
|---:|---:|---:|---:|---:|
| 3 | 47 | 47 | 191 | 191 |
| 4 | 162 | 163 | 1458 | 1459 |
| 5 | 427 | 428 | 6827 | 6828 |
| 6 | 938 | 940 | 23438 | 23440 |
| 8 | 3202 | 3209 | 156866 | 156869 |
| 9 | 5267 | 5274 | 337043 | 337046 |
| 10 | 8202 | 8209 | 664302 | 664306 |
| 12 | 17570 | 17577 | 2125874 | 2125879 |
| 14 | 33322 | 33329 | 5631278 | 5631284 |
| 17 | 74275 | 74282 | 19014179 | 19014186 |
| 18 | 93962 | 93970 | 27154766 | 27154774 |
| 20 | 144802 | 144811 | 52273202 | 52273211 |

## 6. Open questions

What is \(h_3(5)\)? The construction gives \(h_3(5)\ge108\). The remark after CCJK, Proposition 13, gives \(h_3(5)\le146\). Vertex-rooted counting arguments give \(h_3(5)\le136\) (checked in Lean), and show that no admissible graph has 133 or 134 edges (checked in Lean). A computer-assisted argument (a reduction to 50 local types, each excluded by a SAT solver with an LRAT certificate checked by two independent checkers) excludes 135 edges; together these give \(h_3(5)\le133\). The reduction itself is not yet formalized. [EDITOR: insert the proofs from RESULTS/e934_h35_upper/ and RESULTS/e934_h35_135/ as separate sections; status as of 2026-11-29.]

What is \(h_4(4)\)? The construction gives \(h_4(4)\ge163\). The remark after CCJK, Proposition 13, gives \(h_4(4)\le215\); refined counting arguments (to be added) give \(h_4(4)\le207\), checked in Lean. For odd \(\Delta\) the same method gives \(h_4(5)\le566\) and \(h_4(7)\le2528\) (Lean), and a claimed general bound for odd \(\Delta\ge9\) (not yet formalized). The simpler count below gives \(242\). To obtain the upper bounds, root a breadth-first search in the line graph at any edge. A shortest line-graph path of positive length starts by extending through either endpoint of the root edge. At each subsequent step it must leave the current edge through the endpoint opposite to the one it entered. Leaving through the same endpoint would make two nonconsecutive edges share an endpoint and yield a shortcut. Thus the layer at distance \(i\ge1\) has at most \(2(\Delta-1)^i\) edges. If the graph is \(t\)-admissible, all edges are in layers 0 through \(t\), giving
$$
h_t(\Delta)\le 2+2\sum_{i=1}^{t}(\Delta-1)^i.
$$
Substitution of \((t,\Delta)=(3,5)\) and \((4,4)\) gives the stated upper endpoints.[^upper]

## References

- **CCJK.** S. Cambie, W. Cames van Batenburg, R. de Joannis de Verclos and R. Kang. *Maximising line subgraphs of diameter at most \(t\)*. [arXiv:2103.11898v2][ccjk].
- **KMP.** H. Kumar, B. Mohar and S. Pragada. *An improved bound for the strong clique index of graphs*. [arXiv:2607.02698][kmp].

[ccjk]: https://arxiv.org/abs/2103.11898v2
[kmp]: https://arxiv.org/abs/2607.02698v1
[h35lean]: ../../RESULTS/e934_h35_lower/lean/H35_formal_conjectures.lean
[h36lean]: ../../RESULTS/e934_h35_lower/lean/G192_formal_conjectures.lean
[h44lean]: ../../RESULTS/e934_h4_gq/lean/H44_formal_conjectures.lean
[h45lean]: ../../RESULTS/e934_h4_gq/lean/H45_formal_conjectures.lean
[lemma2lean]: ../../RESULTS/e934_h35_lower/lean/Lemma2.lean

[^ccjk-table]: external/ccjk/ccjk.txt, lines 54–61, 86–90 and 189–198. Every entry in a subdivision column is \(B_t(q)+2\) at the largest available \(q\) within budget.

[^product]: external/kmp/kmp.txt, lines 417–445, 447–497 and 549–556. Each entry maximizes \(|E(H)|B_3(Q)+1\) over the stated seeds and degree budget.

[^odd]: external/kmp/kmp.txt, lines 417–445. The 70-edge seed gives 71 at each budget at least four.

[^witt]: external/kmp/kmp.txt, lines 447–497. The 3795-edge seed gives 3796 at each budget at least fifteen.

[^plane-table]: [Plane constructions and graph witnesses](../projective-plane/).
[^gq-table]: [Generalized polygon constructions](../generalized-polygons/).
[^hex-table]: [Hexagon example](../generalized-polygons/lean/H64_formal_conjectures.lean).
[^planar-checks]: [Plane construction and verification](../projective-plane/config/).
[^gq-checks]: [Quadrangle construction](../generalized-polygons/PROOF_G1.md).
[^hex-checks]: [Hexagon computation](../generalized-polygons/lean/H64_formal_conjectures.lean).
[^pent]: [Pentagon counterexample](../generalized-polygons/pent_cex.py).
[^sat]: [Configuration search](../projective-plane/config/config_sat.py).
[^upper]: [Degree-five exclusions](../degree-five-exclusions/) and [general upper bounds](../erdos-934-upper-bounds/).
