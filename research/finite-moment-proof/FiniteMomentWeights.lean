import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Real.Basic

/-!
# Uniqueness of weights on a fixed finite support

At `n` pairwise distinct real nodes, the first `n` moments uniquely determine
the weights. No positivity or nonvanishing assumption on the weights is needed.
The result is the injectivity of the transpose of the square Vandermonde matrix.
-/

set_option autoImplicit false

open scoped BigOperators

namespace FiniteMomentRank

/-- On a fixed support of `n` distinct real nodes, moments of orders `0` through
`n - 1` determine all weights, including signed or zero weights. -/
theorem weights_eq_of_moments_eq {n : ℕ} {x w v : Fin n → ℝ}
    (hx : Function.Injective x)
    (hmom : ∀ k : Fin n,
      (∑ i, w i * x i ^ k.val) = ∑ i, v i * x i ^ k.val) :
    w = v := by
  have hzero : w - v = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx (by
      intro k
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (hmom k))
  exact sub_eq_zero.mp hzero

/-- After a bijection matches the nodes, equality of the first `n` moments
matches the weights under the same bijection. -/
theorem weights_eq_of_matching_nodes {n m : ℕ}
    {x w : Fin n → ℝ} {y v : Fin m → ℝ}
    (e : Fin n ≃ Fin m) (hx : Function.Injective x)
    (hxy : ∀ i, x i = y (e i))
    (hmom : ∀ k : Fin n,
      (∑ i, w i * x i ^ k.val) = ∑ i, v i * y i ^ k.val) :
    w = v ∘ e := by
  apply weights_eq_of_moments_eq hx
  intro k
  calc
    (∑ i, w i * x i ^ k.val) = ∑ i, v i * y i ^ k.val := hmom k
    _ = ∑ i, (v ∘ e) i * x i ^ k.val := by
      symm
      apply Fintype.sum_equiv e
      intro i
      simp only [Function.comp_apply, hxy i]

end FiniteMomentRank
