# Upper bounds for Erdős Problem 934

This note collects computer-checked upper bounds for finite simple graphs. Write
$h_t(d)$ for the least integer $m$ such that every simple graph of maximum degree
at most $d$ and with at least $m$ edges has two edges at distance at least $t$.
The distance between two edges is the minimum distance between their endpoints.
Thus an edge-count bound of $M$ on graphs without such a pair gives
$h_t(d)\le M+1$. The Lean statements use the
[Formal Conjectures definitions](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB934%C2%BB/).

Let $q=d-1$ and $B_t(d)=\sum_{i=0}^{t-2}dq^i+\frac32dq^{t-1}$. The baseline
$h_t(d)\le 1+\lfloor B_t(d)\rfloor$ follows from the remark after Proposition 13
of Cambie, Cames van Batenburg, de Joannis de Verclos, and Kang (CCJK).
[CCJK, §3](https://arxiv.org/html/2103.11898#S3)

## Lean-checked results

| Range | Bound for the threshold | Lean theorem |
| --- | --- | --- |
| Odd $d\ge3$, $t\ge3$ | $h_t(d)\le 1+d\left\lfloor B_t(d)/d-q^{t-1}/(d^2+1)\right\rfloor$ | [`h_le_odd`](UpperGeneral.lean) |
| Odd $d\ge5$, $t=3$ | $h_3(d)\le 1+B_3(d)-2d$ | [`h_three_le_odd_two_degrees`](UpperOddTwoD.lean) |
| $t=4$, $d=5$ | $h_4(5)\le566$ (CCJK baseline 586) | [`h_four_five_le`](H45_upper.lean) |
| $t=4$, $d=7$ | $h_4(7)\le2528$ (CCJK baseline 2570) | [`h_four_seven_le`](H47_upper.lean) |
| $t=4$, $d=9$ | $h_4(9)\le7498$ (CCJK baseline 7570) | [`h_four_nine_le`](H49_upper.lean) |
| $t=4$, $d=4$ | $h_4(4)\le207$ (CCJK baseline 215) | [`h_four_four_le_207`](H44_207.lean) |

For example, the $2d$ improvement gives $h_3(5)\le136$, $h_3(7)\le414$,
and $h_3(9)\le928$, from CCJK baselines of $146$, $428$, and $946$.

The general odd-degree argument quantifies the integrality gap in CCJK's
Claim 14. For odd $d$, the weight coefficient $1/2$ can be lowered to
$1/2-1/(d^2+1)$ using $w(d-w)\le\lfloor d^2/4\rfloor$ for integral $w$.
For $t=3$, degree divisibility and a distance-layer count reduce the extra
$2d$ improvement to excluding a single regular edge count. The proof uses
short-cycle constraints and complementary sets of first steps of shortest
paths. The degree-five result at $t=4$ excludes the remaining regular edge
count by counting cycles modulo $8$.

The stronger $t=3$ proof and the $h_4(5)\le566$ proof were developed by Claude
subagents. Codex formalized them and developed the other bound proofs in this
package. Claude reviewed and reran the Lean checks and independently
reimplemented the finite enumeration used in the degree-nine proof. The
numerical bounds are partial results for #934.

## Prior work checked

- CCJK's Proposition 13 and the following remark give $B_t(d)$, and Claim 14
  identifies its real-valued equality configuration. Cambie's thesis,
  Proposition 6.1.1, states the same baseline in terms of rooted tree sizes.
  CCJK's stronger Theorem 10 assumes an excluded cycle, or the stated
  bipartite setting. The refinements above impose no excluded-cycle
  hypothesis on the input graph.
  [CCJK](https://arxiv.org/html/2103.11898#S3) · [Cambie's thesis, Ch. 6](https://www.math.ru.nl/~stijncambie/PhDthesis_StijnCambie_B5_short_volledig.pdf)
- Kumar, Mohar, and Pragada prove an upper bound for the strong clique index
  ($t=2$) and give constructions yielding lower bounds for $h_3(d)$.
  Cames van Batenburg and Korsky obtain asymptotic lower bounds for the
  edge version by constructing graphs. These papers address different
  inequalities from the bounds in the table. The July 28 working report
  independently reproduces some of the lower bounds and treats degrees at
  most two.
  [Kumar–Mohar–Pragada](https://arxiv.org/html/2607.02698v1) · [Cames van Batenburg–Korsky](https://arxiv.org/html/2608.03965v1#S4) · [July 28 working report](https://www.erdosproblemaday.com/report/934)
- The earlier BitterLemma upper bound is for $(t,d)=(3,4)$. The November 27
  Genbox/Left to Solve formalization proves CCJK's known Theorem 6,
  `2 * h t d ≤ 3 * d ^ t + 2`.
  [BitterLemma artifacts](https://github.com/bitterlemma/erdos-934) · [Genbox formalization](https://lefttosolve.com/p/Erdos934.erdos_934.variants.upper)
- The November 29 search covered the original papers, follow-up preprints,
  the thesis, the public #934 discussion and proof claims, and indexed
  results on arXiv, GitHub, Hexagon, Zenodo, MathOverflow and X. No source
  located in this search states the same general odd-degree refinements or
  the numerical bounds in the table. The Proposition 13 method and the
  equality analysis in CCJK are direct antecedents.
  [#934 discussion](https://www.erdosproblems.com/forum/thread/934) · [#934 proof claims](https://www.erdosproblems.com/forum/thread/934/proof-claims)

## Reproducing the checks

Run from this directory with [Elan](https://github.com/leanprover/elan)
installed. The Lean toolchain and Mathlib commit are pinned here.

```sh
lake update
lake exe cache get
sh check.sh
```

Each source is checked separately because the files repeat the same problem
definitions. The theorem checks report `propext`, `Classical.choice`, and
`Quot.sound`. The finite tables in the degree-nine file are checked via Lean
kernel reduction, which can take several minutes. The sources adapt definitions
from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
and retain its [Apache 2.0 notice](LICENSE).

## Working draft on the leading coefficient

The [leading-coefficient note](LEADING-COEFFICIENT.md) proposes a general improvement on the coefficient `3/2` for `t ≥ 3`. The paper proof has finite exact-arithmetic checks and awaits independent review and Lean formalization.
