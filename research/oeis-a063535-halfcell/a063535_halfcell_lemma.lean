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

namespace A063535HalfCell

/-- Exact isolation threshold, valid for every positive second difference at least two. -/
theorem isolated_of_failure (a b c : ℤ)
    (ha : 0 < a) (hab : a < b) (hd : 2 ≤ c - 2*b + a)
    (hf : a*c ≤ b^2) : 2*b+1 ≤ (b-a+1)^2 := by
  have hm := mul_le_mul_of_nonneg_left hd ha.le
  nlinarith only [hm, hf]

/-- A joint span identity expressed without division or square roots. -/
theorem span_of_failure (a b c : ℤ) (hf : a*c ≤ b^2) :
    4*b*(c-2*b+a)+(c-2*b+a)^2 ≤ (c-a)^2 := by
  nlinarith only [hf]

/-- Under a local span bound, an even positive second difference must be two. -/
theorem delta_two_of_short_span (n a b c : ℤ)
    (hn : 5 ≤ n) (hb : n^2 < b) (hs : 0 ≤ c-a)
    (hu : c-a ≤ 3*n+2) (hd : 0 < c-2*b+a)
    (he : Even (c-2*b+a)) (hf : a*c ≤ b^2) :
    c-2*b+a = 2 := by
  obtain ⟨k,hk⟩ := he
  by_contra hne
  have h4 : 4 ≤ c-2*b+a := by omega
  have hpos : 0 ≤ b := by nlinarith [sq_nonneg n]
  have hm := mul_le_mul_of_nonneg_left h4 hpos
  have hspan := span_of_failure a b c hf
  have hsq := mul_nonneg (show 0 ≤ 4*n-(c-a) by omega)
    (show 0 ≤ 4*n+(c-a) by omega)
  nlinarith only [hm,hspan,hsq,hb,sq_nonneg (c-2*b+a)]

/-- With witnesses in the adjacent cells, the middle prime is confined to
an exact integer window. L and U are the outer composite boundaries. -/
theorem position_of_failure (L U a b c : ℤ)
    (ha : 0 < a) (hab : a < b) (hL : L < a) (hU : c < U)
    (hd : 2 ≤ c-2*b+a) (hf : a*c ≤ b^2) :
    2*b+1 ≤ (b-L)^2 ∧ 2*b+1 ≤ (U-b-2)^2 := by
  have h := isolated_of_failure a b c ha hab hd hf
  have hleft := mul_nonneg (show 0 ≤ (b-L)-(b-a+1) by omega)
    (show 0 ≤ (b-L)+(b-a+1) by omega)
  have hright := mul_nonneg (show 0 ≤ (U-b-2)-(b-a+1) by omega)
    (show 0 ≤ (U-b-2)+(b-a+1) by omega)
  constructor <;> nlinarith only [h,hleft,hright]

end A063535HalfCell
#print axioms A063535HalfCell.isolated_of_failure
#print axioms A063535HalfCell.span_of_failure
#print axioms A063535HalfCell.delta_two_of_short_span
#print axioms A063535HalfCell.position_of_failure
