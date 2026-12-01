Finite atomic moments: rank and exact recovery

This project gives complete Lean proofs of the Hankel rank formula and
finite-moment reconstruction statements. It formalizes classical mathematics;
it does not claim a new solution of an open problem or formalization priority.

Read PROOF.txt for the complete mathematical argument in Chinese.

Pinned environment
------------------
Lean: leanprover/lean4:v4.33.1
Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474
All dependency revisions are recorded in lake-manifest.json.

Reproduce
---------
Install elan/Lean if needed, then from this directory run:

  lake exe cache get
  python3 verify.py

The first command downloads the official compiled Mathlib cache. The second
builds the complete local proof project, runs Audit.lean, and checks that every
reported axiom is one of propext, Classical.choice, and Quot.sound.

The proof sources contain no sorry, admit, new axioms, or native_decide.
Compilation is by the Lean kernel; no floating-point numerical test is used
as a substitute for a universal proof.

Verification files
------------------
verification/build.log       Complete final project build output.
verification/axioms.log      Axiom dependencies of exported theorems.
verification/lean-version.log
verification/result.json    Outcome, dependency pin, and source SHA-256 hashes.

The deliverable is a standalone proof project. The recorded verification is
local Lean verification, not an acceptance or merge by Left to Solve.
