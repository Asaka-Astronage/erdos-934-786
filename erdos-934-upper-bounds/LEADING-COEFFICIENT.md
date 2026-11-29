# Erdős #934. A working proof on the leading coefficient

For integers $t\ge3$ and $d\ge2$, let $h_t(d)-1$ be the largest number of edges in a finite simple graph of maximum degree at most $d$ where every two distinct edges have an endpoint pair at graph distance at most $t-1$. This [working proof](leading-coefficient-proof.md) gives

$$
h_t(d)\le 1+\left(\frac32-\frac{2^{-(t-1)}}{57}\right)d^t .
$$

In particular it gives $\limsup_{d\to\infty}h_3(d)/d^3\le341/228$. The sharper coefficient for $t=4$ in the paper is $3/2-1/424$. The argument combines two bounds on direction correlations in balls. The paper also gives separate estimates at finite degrees. Its bound for $h_4(4)$ is 211, and the existing [Lean theorem](H44_207.lean) gives the stronger bound of 207.

The comparison is with the leading coefficient $3/2$ in the upper bound of Cambie, Cames van Batenburg, de Joannis de Verclos, and Kang. The [prior-work note](leading-coefficient-prior-work.md) records the scope of the search, including overlap with older distance-regular graph results for some finite cases. [CCJK, *Maximising line subgraphs of diameter at most t*](https://arxiv.org/abs/2103.11898)

## Exact-arithmetic replay

```sh
python3 -B check_leading_coefficient.py
```

The script checks the finite coefficient comparisons, selected graph identities and finite-degree inequalities. It includes an enumeration of the 1,024 labelled graphs on five vertices and checks on the two included graph examples. The general reduction to the scalar inequalities is a written, AI-assisted proof. It awaits independent review and Lean formalization.
