import OMAStatements.S_oeis_a063535

/-!
# A063535: localization to isolated primes in Oppermann half-cells

The positive second difference case is split into triples without a
local two-prime witness or neighboring-cell span, and triples with such a
span. In the latter case a counterexample must have second difference two
and satisfy two explicit quadratic position constraints. H1 handles the
remaining uncovered triples, H2 handles the localized candidates.
-/

namespace OMA.R_oeis_a063535_R3

/-!
A063535: a short interval containing the middle prime of a consecutive
prime triple and at least one other prime cannot host a counterexample.
This is an arithmetic lemma for the finite witness verifier, not the full
OEIS conjecture. The arithmetic lemmas have been checked in Lean.
-/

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


def p (k : ℕ) : ℤ := (Nat.nth Nat.Prime k : ℤ)

def delta (k : ℕ) : ℤ := p (k+2) - 2*p (k+1) + p k

/-- L,U delimit the cell containing the middle prime; X,Y delimit
that cell together with its two neighbors. -/
def Cell (n L U X Y : ℤ) : Prop :=
  5 ≤ n ∧
  ((L = n^2 ∧ U = n^2+n ∧ X = n^2-n ∧ Y = n^2+2*n+1) ∨
   (L = n^2+n ∧ U = n^2+2*n+1 ∧ X = n^2 ∧ Y = n^2+3*n+2))

lemma cell_bounds (n L U X Y : ℤ) (h : Cell n L U X Y) :
    5 ≤ n ∧ n^2 ≤ L ∧ U ≤ L+n+1 ∧ Y-X ≤ 3*n+2 := by
  rcases h with ⟨hn,h⟩
  rcases h with ⟨hL,hU,hX,hY⟩ | ⟨hL,hU,hX,hY⟩ <;>
    refine ⟨hn, ?_, ?_, ?_⟩ <;> nlinarith

def HasWitness (k : ℕ) : Prop :=
  ∃ n L U X Y : ℤ, ∃ j : ℕ,
    Cell n L U X Y ∧ L < p (k+1) ∧ p (k+1) < U ∧
    L < p j ∧ p j < U ∧ j ≠ k+1

def Covered (k : ℕ) : Prop :=
  ∃ n L U X Y : ℤ,
    Cell n L U X Y ∧ L < p (k+1) ∧ p (k+1) < U ∧
    X < p k ∧ p (k+2) < Y

/-- Gap bound needed only for positive-difference triples lacking both a
second prime in the middle cell and an adequate neighboring-cell span. -/
def H1 : Prop := ∀ k : ℕ, 4 ≤ k → 0 < delta k →
  ¬ HasWitness k → ¬ Covered k → (p (k+1)-p k)^2 < 2*p k

/-- Gap bound for the isolated, delta-two candidates inside the exact
quadratic position window in a covered triple. -/
def H2 : Prop := ∀ k : ℕ, ∀ n L U X Y : ℤ, 4 ≤ k →
  Cell n L U X Y → L < p (k+1) → p (k+1) < U →
  X < p k → p (k+2) < Y → ¬ HasWitness k →
  delta k = 2 → 2*p (k+1)+1 ≤ (p (k+1)-X)^2 →
  2*p (k+1)+1 ≤ (Y-p (k+1)-2)^2 →
  (p (k+1)-p k)^2 < 2*p k

lemma p_mono : StrictMono p := by
  intro i j hij
  unfold p
  exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime hij)

lemma p_pos (k : ℕ) : 0 < p k := by
  unfold p
  exact_mod_cast (Nat.prime_nth_prime k).pos

lemma p_odd (j : ℕ) (hj : 1 ≤ j) : p j % 2 = 1 := by
  have h2j : 2 < Nat.nth Nat.Prime j := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hj
  have ho : Nat.nth Nat.Prime j % 2 = 1 := by
    rcases (Nat.prime_nth_prime j).eq_two_or_odd with e | e <;> omega
  unfold p
  exact_mod_cast ho

lemma positive_of_product (a b c : ℤ) (ha : 0 < a)
    (h : b^2 < a*c) : 0 < c-2*b+a := by
  by_contra! hn
  have hm := mul_nonpos_of_nonneg_of_nonpos ha.le hn
  nlinarith only [hm, h, sq_nonneg (b-a)]

lemma product_of_gap (a b c : ℤ) (ha : 0 < a)
    (hd : 2 ≤ c-2*b+a) (hg : (b-a)^2 < 2*a) : b^2 < a*c := by
  have hm := mul_le_mul_of_nonneg_left hd ha.le
  nlinarith only [hm,hg]

lemma reverse_tail (h1 : H1) (h2 : H2) (k : ℕ)
    (hk : 4 ≤ k) (h : 0 < delta k) :
    p (k+1)^2 < p k * p (k+2) := by
  have ha := p_pos k
  have hab : p k < p (k+1) := p_mono (by omega)
  have hbc : p (k+1) < p (k+2) := p_mono (by omega)
  have ho1 := p_odd k (by omega)
  have ho2 := p_odd (k+1) (by omega)
  have ho3 := p_odd (k+2) (by omega)
  unfold delta at h
  have hd : 2 ≤ p (k+2)-2*p (k+1)+p k := by omega
  have he : Even (p (k+2)-2*p (k+1)+p k) := by
    refine ⟨(p (k+2)-2*p (k+1)+p k)/2, ?_⟩
    omega
  by_cases hw : HasWitness k
  · obtain ⟨n,L,U,X,Y,j,hcell,hbL,hbU,hqL,hqU,hne⟩ := hw
    obtain ⟨hn,hL,hU,_⟩ := cell_bounds n L U X Y hcell
    have hprev : p j < p (k+1) → p j ≤ p k := by
      intro hj
      have hjk : j ≤ k := by
        by_contra! hn
        have := p_mono.monotone (show k+1 ≤ j by omega)
        omega
      exact p_mono.monotone hjk
    have hnext : p (k+1) < p j → p (k+2) ≤ p j := by
      intro hj
      have hjk : k+2 ≤ j := by
        by_contra! hn
        have := p_mono.monotone (show j ≤ k+1 by omega)
        omega
      exact p_mono.monotone hjk
    have hne' : p j ≠ p (k+1) := fun e => hne (p_mono.injective e)
    exact two_witnesses_safe n L U (p k) (p (k+1)) (p (k+2))
      (p j) hn hL hU ha hab hbc hbL hbU hqL hqU hne' hd hprev hnext
  · by_cases hc : Covered k
    · obtain ⟨n,L,U,X,Y,hcell,hbL,hbU,hX,hY⟩ := hc
      obtain ⟨hn,hL,_,hs⟩ := cell_bounds n L U X Y hcell
      by_contra! hf
      have htwo := delta_two_of_short_span n (p k) (p (k+1)) (p (k+2))
        hn (by omega) (by omega) (by omega) h he hf
      obtain ⟨hl,hr⟩ := position_of_failure X Y (p k) (p (k+1)) (p (k+2))
        ha hab hX hY hd hf
      have hg := h2 k n L U X Y hk hcell hbL hbU hX hY hw htwo hl hr
      exact (not_lt_of_ge hf) (product_of_gap _ _ _ ha hd hg)
    · exact product_of_gap _ _ _ ha hd (h1 k hk h hw hc)

lemma p5 : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by norm_num : Nat.Prime 13)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a063535.main := by
  intro h1 h2
  ext q
  constructor
  · rintro ⟨k,rfl,h⟩
    refine ⟨k,rfl,?_⟩
    have hi : p (k+1)^2 < p k * p (k+2) := by
      unfold p
      exact_mod_cast h
    exact positive_of_product _ _ _ (p_pos k) hi
  · rintro ⟨k,rfl,h⟩
    refine ⟨k,rfl,?_⟩
    rcases Nat.lt_or_ge k 4 with hk | hk
    · interval_cases k <;>
        simp only [Nat.reduceAdd, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
          Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
          p5] at h ⊢ <;> norm_num at h ⊢
    · have hi := reverse_tail h1 h2 k hk h
      unfold p at hi
      exact_mod_cast hi

end OMA.R_oeis_a063535_R3
