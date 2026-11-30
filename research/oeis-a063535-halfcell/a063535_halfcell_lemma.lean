import Mathlib

/-!
A063535: a short interval containing the middle prime of a consecutive
prime triple and at least one other prime cannot host a counterexample.
This is an arithmetic lemma for the finite witness verifier, not the full
OEIS conjecture. This draft has not been compiled in Lean.
-/
namespace A063535HalfCell

/-- If `q` is another prime in the same short cell as the middle prime `b`,
then consecutiveness supplies `q ≤ a` or `c ≤ q`, as appropriate.
The lemma needs only these order implications, not the primality predicate. -/
theorem two_witnesses_safe
    (n L U a b c q : ℤ)
    (hn : 5 ≤ n) (hL : n ^ 2 ≤ L) (hw : U ≤ L + n + 1)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hbL : L < b) (hbU : b < U)
    (hqL : L < q) (hqU : q < U) (hne : q ≠ b)
    (hD : 2 ≤ c - 2 * b + a)
    (hprev : q < b → q ≤ a) (hnext : b < q → c ≤ q) :
    b ^ 2 < a * c := by
  have hgap : b - a ≤ n + 1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hp := hprev h
      omega
    · have hp := hnext h
      omega
  by_contra! hbad
  have hmul := mul_le_mul_of_nonneg_left hD ha.le
  have hid : a * c - b ^ 2 = a * (c - 2 * b + a) - (b - a) ^ 2 := by ring
  have hgg : 2 * a ≤ (b - a) ^ 2 := by linarith only [hmul, hid, hbad]
  have hsq := mul_nonneg
    (show 0 ≤ n + 2 - (b - a + 1) by omega)
    (show 0 ≤ n + 2 + (b - a + 1) by omega)
  have hnpoly := mul_nonneg (show 0 ≤ n - 5 by omega) (show 0 ≤ n + 1 by omega)
  nlinarith only [hgg, hsq, hnpoly, hL, hbL]

end A063535HalfCell
