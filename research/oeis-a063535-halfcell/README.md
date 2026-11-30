# A063535: two-prime half-cell witness verifier

Status: mathematical partial result and independently executed C++ verification, **not a proof of the universal conjecture**. The supplied Lean lemma is an uncompiled draft; the C++ output is not a Lean kernel certificate.

## Arithmetic lemma

For consecutive primes a < b < c, put g = b-a, D = c-2b+a. Then ac-b² = aD-g². In particular b² < ac implies D > 0. For odd primes D > 0 implies D >= 2. Thus a counterexample to the converse satisfies g² >= aD >= 2a, or (g+1)² >= 2b+1.

For n >= 5, consider the open half-cells (n²,n(n+1)) and (n(n+1),(n+1)²), each of length at most n+1. Their boundaries are composite. Suppose b lies in such a cell and there is another prime q in the cell. If q < b, consecutiveness gives q <= a, so g < n+1. If q > b, consecutiveness gives c <= q, so c-b < n+1; since D > 0, g < c-b < n+1. Either way g <= n+1. But (n+2)² <= 2n² for n >= 5, contradicting (g+1)² >= 2b+1 > 2n².

Consequently, for middle primes at least 25, a counterexample is possible only in a singleton half-cell. Empty cells have no candidate, and cells with two distinct prime witnesses require no further prime enumeration. The eight small middle primes below 25 can be checked individually. This reduction uses neither RH nor Oppermann's conjecture.

## Executed verification

Four disjoint chunks covered every n from 5 to 10,000,000, inclusive, and the first chunk also checked the eight small middle primes. Across 19,999,992 half-cells, 19,999,986 had two prime witnesses, six were singleton, and none was empty. All singleton cases were checked directly; the largest singleton index was n=17. No counterexample was found. The resulting finite verification covers every consecutive-prime triple with middle prime b < 100,000,020,000,001. The sum of reported run times is approximately 36 seconds.

This is an independent computational check, not a new record for the numerical range of A063535. The contribution is the sparse local-witness criterion and its implementation. The unbounded singleton-cell question remains unresolved.

## Reproduction

Build the verifier with:

    g++ -std=c++17 -O3 -fopenmp a063535_halfcell_verify.cpp -o verify

Run:

    OMP_NUM_THREADS=4 ./verify 1000000 5
    OMP_NUM_THREADS=4 ./verify 4000000 1000001
    OMP_NUM_THREADS=4 ./verify 7000000 4000001
    OMP_NUM_THREADS=4 ./verify 10000000 7000001

The program uses the deterministic seven-base Miller–Rabin test for unsigned 64-bit integers, as documented at https://miller-rabin.appspot.com/, and 128-bit arithmetic for exact products. It seeks at most two prime witnesses in each cell, enumerating the cell to exhaustion only when a second prime is not found. It returns a failure code for any counterexample or a cell-count inconsistency. Raw logs are included.

## Files

- a063535_halfcell_verify.cpp — executed C++ verifier.
- a063535_halfcell_results.txt — raw outputs from the four chunks.
- a063535_halfcell_lemma.lean — uncompiled arithmetic-lemma draft, with no claim of kernel acceptance.

No upstream proof pull request is warranted by these finite results alone.
