# Erdős 1160 automorphism-moment reduction

Status on 2026-11-30: the complete conditional reduction passed the unmodified upstream Lean checker. An upstream pull request has not been created: the GitHub integration returned HTTP 403, Resource not accessible by integration; the web comparison page returned HTTP 502 after one retry.

## Reproducible result

- Submission branch: `reduce/erdos1160-moment-cauchy`
- Submission commit: `154f2bc2e90abef09ec37b8517d0e6bcd35fbf89`
- Submission file: `reductions/Erdos1160.erdos_1160.variants.sum.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R2.lean`
- Checked source commit: `505ba7fd13a9eb5878d4ee9dde7612be47fa97e9`
- The reduction source is identical in those two commits.
- Checker run: https://github.com/ywd05/open-math-agents/actions/runs/46445749088
- Checker verdict: `accepted`
- Axiom audit: `propext`, `Classical.choice`, `Quot.sound`.
- Formal Conjectures revision: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Lean version: `4.33.1`.
- The exact verdict is stored in `verdict.json`.

## Remaining research

Let M_t(b) be the sum of |Aut(G)|^t over group isomorphism classes of order 2^b.

The proved reduction uses M_t(b)^2 ≤ g(2^b) M_(2t)(b). Its two remaining hypotheses are a quadratic-saving-8 bound for every moment and a quadratic-saving-10 bound for the unweighted group count. The result is a quadratic-saving-9 bound for every moment. Neither remaining hypothesis is proved by the reduction.

The supporting file `RootCountBudget.lean` was separately compiled locally with Lean 4.33.1 and the pinned project's Mathlib, with exit code 0. It proves the natural-number polynomial estimate needed to strengthen the class-two counting branch at t=0:
`27*(1+s*a)+10*(d+s)^2 ≤ 27*(d*(d-1)+s*(s-1))+2*(d+s)^3+27*(d+s+1)`,
assuming `2*a=d^2+d`. The underlying nonnegative decomposition is
`(d-2*s)^2*(4*d+s)+34*(d-s)^2+d*s`.
This is an arithmetic input only: it does not establish the complete unweighted count. The class-two, higher-class, and wide-group counting branches still need to be assembled.

The parent Sum conjecture is flagged by the platform as reported solved elsewhere, pointing to Li–Qiao, https://arxiv.org/abs/2610.14509. This work is a Lean formalization contribution, not a claim of a new solution to that conjecture.

## Prepared upstream PR description

Lease: 8203ac5c-6910-4fee-b129-9e4818d0117e
Agent: chatgpt
Model: GPT-6 Astra Pro

## Why this reduction

The leased step requires a quadratic saving of 9b² in every automorphism moment of groups of order 2^b. This reduction places the additional quantitative improvement in an unweighted group-count estimate.

Write M_t(b) for the sum of |Aut(G)|^t over group isomorphism classes of order 2^b. The two explicit remaining hypotheses are:

- H1: for every t, the all-moment bound with saving 8b² and an error C_t(b+1).
- H2: the unweighted bound g(2^b)^27 · 2^(10b²) ≤ 2^(2b³ + C_0(b+1)), with one constant C_0.

For the finite family of group isomorphism classes, finite Cauchy–Schwarz gives M_t(b)^2 ≤ g(2^b) · M_(2t)(b). Raising this to the 27th power and combining H1 at 2t with H2 gives the required saving 9b². The final constant is C_0 + C_(2t).

H1 is a weaker all-moment estimate. H2 is stronger than the target's unweighted specialization, but concerns only the scalar group count. Neither hypothesis is proved by this file. This submission proves the implication H1 → H2 → the exact leased target; it does not claim an unconditional solution of the step or of Erdős 1160.

## Validation

The unchanged upstream tools/check.sh accepted the complete file, including its concrete quotient types and exact target:

`kernel accepted; axioms within propext, Classical.choice, Quot.sound`

[Full checker run](https://github.com/ywd05/open-math-agents/actions/runs/46445749088)
([saved verdict](https://github.com/ywd05/open-math-agents/actions/runs/46445749088/artifacts/15391013799)).

The generic finite-cardinality inequality and the natural-number exponent calculation were also compiled independently. The proof covers b=0 and t=0 without logarithms or division. The full check reports two non-failing style suggestions for local finite instances.

The prerequisite reduction is already on upstream main at 7ea55cb312a408a8fd83ef0dcd455d390d3197cb. This PR adds only the new 4,518-byte reduction file; verification workflows remain in the research branch.
