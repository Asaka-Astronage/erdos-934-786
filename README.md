# Computer-assisted work on Erdős problems

- **Erdős #934.** The extremal threshold for simple graphs is h₄(3) = 47. The known 46-edge example arises by subdividing one edge of the Tutte–Coxeter graph, as in the construction of Cambie, Cames van Batenburg, de Joannis de Verclos, and Kang. The proof package rules out 47 or more edges using two SAT encodings and LRAT checkers. Kumar, Mohar, and Pragada give related results for h₃(Δ). [Cambie et al., discussion after Theorem 10](https://arxiv.org/html/2103.11898) · [Kumar–Mohar–Pragada](https://arxiv.org/abs/2607.02698)
- **Erdős #786.** Erdős’s 1980 survey attributes the strict upper natural density bound below 1/e for products of distinct elements to Ruzsa. This package reconstructs a proof of that bound, with Lean verification of the algebraic steps and Poisson inequalities. Gessel previously obtained a bound of 7/8 when natural density exists, and Li gave an upper logarithmic density bound of 1/2 and a finite density gap. [Erdős, p. 114](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=26) · [Gessel’s proof and formalization](https://gist.github.com/declangessel/f807fd0a11bea766cd1d2e7ae717b7a3) · [Li](https://arxiv.org/abs/2609.37471)

[Download the proofs, sources and verification instructions](erdos-934-786-publication.zip). These AI-assisted research notes are open for external mathematical review.

## Additional upper bounds for Erdős #934

The [Lean sources and prior-work notes](erdos-934-upper-bounds/) cover two general odd-degree bounds, including the improvement by 2d for t = 3 and odd d ≥ 5, and four numerical bounds for t = 4. The notes credit Cambie et al. for the baseline and identify the contribution of Claude and Codex.

[Working manuscripts, proofs, certificates, prior work and verification status](WORKING-NOTES.md)

The [local-modification manuscript](extremal-graph-note/NOTE.md), [literal-edge convention](literal-edge-counts/), and [density separation for #786](density-separation/RESULT_codex_b.md) include additional constructions. The two-edge surgery G2 works for ordinary quadrangles. Its extension to general polygons fails in the pentagonal configuration in $W(11)$. The one-vertex construction G1 survives. The paper and LRAT checks give $108\le h_3(5)\le127$. The separate [Lean reduction to 4,225 finite inputs](degree-five-exclusions/conditional-lean/H35_127.lean) is conditional. The verification record for that particular encoding still leaves four inputs open. The [paper reduction at 127](degree-five-exclusions/127/REPORT_FULL.md) uses a different, independently checked family.

[Degree-four manuscript and finite checker](degree-four-exclusions/206/PROOF.md). The manuscript proposes a bound of 205. The published Lean bound is 207. The 204-edge case remains open in the manuscript.
