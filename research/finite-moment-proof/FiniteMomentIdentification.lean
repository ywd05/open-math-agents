import FiniteMomentRecovery
import FiniteMomentWeights
import Mathlib.Logic.Equiv.Set

/-!
# Identification of a finite atomic model from its first twice-order moments

Two models with exactly `n` distinct real nodes and nonzero weights agree up to
a simultaneous reindexing of nodes and weights if their moments of orders
`0, ..., 2*n - 1` agree. The atom count is fixed in the statement; the theorem
does not assert uniqueness against models with arbitrarily many atoms.

The result includes `n = 0` and permits signed weights. Positive weights are a
special case. The proof first identifies the support polynomial, then its root
set, and finally the weights via the square Vandermonde system.
-/

set_option autoImplicit false

namespace FiniteMomentRank

noncomputable section

/-- Equal node polynomials have exactly the same real node sets. -/
theorem range_eq_of_nodePolynomial_eq {n m : ℕ}
    {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hpoly : nodePolynomial x = nodePolynomial y) :
    Set.range x = Set.range y := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    have hroot : (nodePolynomial x).eval (x i) = 0 :=
      (nodePolynomial_eval_eq_zero_iff x (x i)).mpr ⟨i, rfl⟩
    rw [hpoly] at hroot
    obtain ⟨j, hj⟩ := (nodePolynomial_eval_eq_zero_iff y (x i)).mp hroot
    exact ⟨j, hj.symm⟩
  · rintro ⟨j, rfl⟩
    have hroot : (nodePolynomial y).eval (y j) = 0 :=
      (nodePolynomial_eval_eq_zero_iff y (y j)).mpr ⟨j, rfl⟩
    rw [← hpoly] at hroot
    obtain ⟨i, hi⟩ := (nodePolynomial_eval_eq_zero_iff x (y j)).mp hroot
    exact ⟨i, hi.symm⟩

/-- Injective enumerations of the same finite node set differ by a bijection. -/
theorem exists_equiv_matching_nodes {n m : ℕ}
    {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hrange : Set.range x = Set.range y) :
    ∃ e : Fin n ≃ Fin m, ∀ i, x i = y (e i) := by
  let e : Fin n ≃ Fin m :=
    (Equiv.ofInjective x hx).trans
      ((Equiv.setCongr hrange).trans (Equiv.ofInjective y hy).symm)
  refine ⟨e, ?_⟩
  intro i
  change x i = y ((Equiv.ofInjective y hy).symm
    ((Equiv.setCongr hrange) ((Equiv.ofInjective x hx) i)))
  rw [Equiv.apply_ofInjective_symm hy]
  rfl

/-- The first `2*n` moments identify a model of exactly `n` distinct real atoms
with nonzero weights, up to a simultaneous reindexing of nodes and weights. -/
theorem finite_moment_identification {n : ℕ} {x w y v : Fin n → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hw : ∀ i, w i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hm : ∀ k : ℕ, k < 2 * n → moment x w k = moment y v k) :
    ∃ e : Fin n ≃ Fin n, (∀ i, x i = y (e i)) ∧ w = v ∘ e := by
  have hpoly := nodePolynomial_eq_of_moments_eq hx hy hw hv hm
  obtain ⟨e, he⟩ := exists_equiv_matching_nodes hx hy
    (range_eq_of_nodePolynomial_eq hpoly)
  refine ⟨e, he, weights_eq_of_matching_nodes e hx he ?_⟩
  intro k
  exact hm k.val (lt_of_lt_of_le k.isLt (Nat.le_mul_of_pos_left n (by decide)))

end

end FiniteMomentRank
