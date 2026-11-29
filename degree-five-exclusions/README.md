# Lean-checked degree-five exclusions for Erdős Problem 934

[`H35_131.lean`](H35_131.lean) verifies that no graph of maximum degree at
most five with 131, 132, 133, or 134 edges satisfies the qualifying
condition for $h_3(5)$. It also excludes 130 edges when a vertex of degree
four exists. The formal definition of the condition appears in the file.

The same file proves $h_3(5)\le131$ **conditional on excluding 135 edges**.
The previously posted unconditional bound is $h_3(5)\le136$.
The 135-edge assumption is explicit in the final theorem. [Earlier Lean bounds and references](../erdos-934-upper-bounds/README.md)

Claude coordinated independent checks and Codex wrote the Lean proofs.
With Elan installed, run `lake update`, `lake exe cache get`, and
`lake env lean H35_131.lean` in this directory.

## Upper bound of 131 with certificates for the 135-edge case

The 135-edge case now has a Lean reduction to 50 concrete CNFs, all refuted
by external LRAT certificates and two checkers. Together with the exclusions
above this gives the computer-assisted bound $h_3(5)\le131$.
[Proof, certificate downloads and reproduction](H35-131.md).
