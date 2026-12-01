import FiniteMomentRank
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
import Mathlib.Tactic.Linarith

/-!
# Recovery of the support polynomial from finitely many moments

For `n` distinct real nodes with nonzero weights, the first `2*n` moments
determine the unique monic degree-`n` polynomial vanishing at all nodes.
Its coefficients solve the usual Hankel linear system. A final theorem makes
the required moment range `0 ≤ k < 2*n` explicit.

The zero-node case is included: the support polynomial is `1` and the
coefficient vector is the unique function on `Fin 0`.
-/

set_option autoImplicit false

open scoped BigOperators
open Polynomial

namespace FiniteMomentRank

noncomputable section

/-- The `k`th moment of a finite weighted collection of nodes. -/
def moment {n : ℕ} (x w : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i, w i * x i ^ k

/-- The monic degree-`n` polynomial with the given lower coefficients. -/
def monicFromCoeffs {n : ℕ} (c : Fin n → ℝ) : ℝ[X] :=
  X ^ n + ∑ j, C (c j) * X ^ j.val

/-- The polynomial whose roots are precisely the nodes, with multiplicity. -/
def nodePolynomial {n : ℕ} (x : Fin n → ℝ) : ℝ[X] :=
  ∏ i, (X - C (x i))

/-- The `n` equations using only moments with indices below `2*n`. -/
def momentSystem {n : ℕ} (x w c : Fin n → ℝ) : Prop :=
  ∀ k : Fin n, (∑ j : Fin n, c j * moment x w (j.val + k.val)) =
    -moment x w (n + k.val)

@[simp] theorem eval_monicFromCoeffs {n : ℕ} (c : Fin n → ℝ) (z : ℝ) :
    (monicFromCoeffs c).eval z = z ^ n + ∑ j, c j * z ^ j.val := by
  simp [monicFromCoeffs, Polynomial.eval_finsetSum]

theorem monicFromCoeffs_monic {n : ℕ} (c : Fin n → ℝ) :
    (monicFromCoeffs c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt c)

@[simp] theorem monicFromCoeffs_natDegree {n : ℕ} (c : Fin n → ℝ) :
    (monicFromCoeffs c).natDegree = n := by
  unfold monicFromCoeffs
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt
    (by simpa using Polynomial.degree_sum_fin_lt c), Polynomial.natDegree_X_pow]

theorem nodePolynomial_monic {n : ℕ} (x : Fin n → ℝ) :
    (nodePolynomial x).Monic :=
  Polynomial.monic_prod_X_sub_C x Finset.univ

@[simp] theorem nodePolynomial_natDegree {n : ℕ} (x : Fin n → ℝ) :
    (nodePolynomial x).natDegree = n := by
  simp [nodePolynomial]

@[simp] theorem nodePolynomial_eval_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) (z : ℝ) :
    (nodePolynomial x).eval z = 0 ↔ ∃ i, z = x i := by
  simp [nodePolynomial, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem nodePolynomial_eq_monicFromCoeffs {n : ℕ} (x : Fin n → ℝ) :
    nodePolynomial x = monicFromCoeffs (fun j : Fin n => (nodePolynomial x).coeff j.val) := by
  have h := (nodePolynomial_monic x).as_sum
  rw [nodePolynomial_natDegree] at h
  unfold monicFromCoeffs
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ => C ((nodePolynomial x).coeff j) * X ^ j) n]
  exact h

/-- Expanding the Hankel equations amounts to taking moments of the residual
polynomial evaluated at the nodes. -/
theorem residual_moment_identity {n : ℕ} (x w c : Fin n → ℝ) (k : ℕ) :
    (∑ i, (w i * (x i ^ n + ∑ j, c j * x i ^ j.val)) * x i ^ k) =
      moment x w (n + k) + ∑ j, c j * moment x w (j.val + k) := by
  calc
    (∑ i, (w i * (x i ^ n + ∑ j, c j * x i ^ j.val)) * x i ^ k) =
        ∑ i, (w i * x i ^ (n + k) + ∑ j, c j * (w i * x i ^ (j.val + k))) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [pow_add, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro j _
        ring
    _ = moment x w (n + k) + ∑ j, c j * moment x w (j.val + k) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp only [moment, Finset.mul_sum]

/-- For distinct nodes and nonzero weights, the Hankel equations are equivalent
to vanishing of the recovered polynomial at every node. -/
theorem momentSystem_iff_node_vanish {n : ℕ} {x w c : Fin n → ℝ}
    (hx : Function.Injective x) (hw : ∀ i, w i ≠ 0) :
    momentSystem x w c ↔ ∀ i, x i ^ n + ∑ j, c j * x i ^ j.val = 0 := by
  constructor
  · intro h
    have hz : (fun i => w i * (x i ^ n + ∑ j, c j * x i ^ j.val)) = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx
      intro k
      rw [residual_moment_identity, h k]
      exact add_neg_cancel _
    intro i
    have hi := congrFun hz i
    exact (mul_eq_zero.mp hi).resolve_left (hw i)
  · intro h k
    have hz : (∑ i, (w i * (x i ^ n + ∑ j, c j * x i ^ j.val)) * x i ^ k.val) = 0 := by
      simp [h]
    rw [residual_moment_identity] at hz
    linarith

/-- Distinct nodes give uniqueness of the lower coefficients of a monic
polynomial that vanishes at those nodes. -/
theorem coeffs_unique_of_node_vanish {n : ℕ} {x c d : Fin n → ℝ}
    (hx : Function.Injective x)
    (hc : ∀ i, x i ^ n + ∑ j, c j * x i ^ j.val = 0)
    (hd : ∀ i, x i ^ n + ∑ j, d j * x i ^ j.val = 0) : c = d := by
  have hz : (fun j => c j - d j) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hx
    intro i
    simp only [sub_mul, Finset.sum_sub_distrib]
    have hci := hc i
    have hdi := hd i
    linarith
  funext j
  exact sub_eq_zero.mp (congrFun hz j)

/-- The Hankel system has exactly one coefficient vector. Its existence is
witnessed explicitly by the coefficients of the product over the nodes. -/
theorem existsUnique_momentSystem {n : ℕ} {x w : Fin n → ℝ}
    (hx : Function.Injective x) (hw : ∀ i, w i ≠ 0) :
    ∃! c : Fin n → ℝ, momentSystem x w c := by
  let c : Fin n → ℝ := fun j => (nodePolynomial x).coeff j.val
  have hc : ∀ i, x i ^ n + ∑ j, c j * x i ^ j.val = 0 := by
    intro i
    have he : (nodePolynomial x).eval (x i) = 0 :=
      (nodePolynomial_eval_eq_zero_iff x (x i)).mpr ⟨i, rfl⟩
    rw [nodePolynomial_eq_monicFromCoeffs, eval_monicFromCoeffs] at he
    exact he
  refine ⟨c, (momentSystem_iff_node_vanish hx hw).mpr hc, ?_⟩
  intro d hd
  exact coeffs_unique_of_node_vanish hx ((momentSystem_iff_node_vanish hx hw).mp hd) hc

/-- Every solution of the moment equations recovers exactly the product of the
linear factors of the nodes, so it has no additional roots. -/
theorem monicFromCoeffs_eq_nodePolynomial {n : ℕ} {x w c : Fin n → ℝ}
    (hx : Function.Injective x) (hw : ∀ i, w i ≠ 0)
    (hc : momentSystem x w c) : monicFromCoeffs c = nodePolynomial x := by
  have hprod : ∀ i, x i ^ n +
      ∑ j : Fin n, (nodePolynomial x).coeff j.val * x i ^ j.val = 0 := by
    intro i
    have he := (nodePolynomial_eval_eq_zero_iff x (x i)).mpr ⟨i, rfl⟩
    rw [nodePolynomial_eq_monicFromCoeffs, eval_monicFromCoeffs] at he
    exact he
  have heq := coeffs_unique_of_node_vanish hx
    ((momentSystem_iff_node_vanish hx hw).mp hc) hprod
  rw [heq, ← nodePolynomial_eq_monicFromCoeffs]

theorem recoveredPolynomial_roots {n : ℕ} {x w c : Fin n → ℝ}
    (hx : Function.Injective x) (hw : ∀ i, w i ≠ 0)
    (hc : momentSystem x w c) (z : ℝ) :
    (monicFromCoeffs c).eval z = 0 ↔ ∃ i, z = x i := by
  rw [monicFromCoeffs_eq_nodePolynomial hx hw hc]
  exact nodePolynomial_eval_eq_zero_iff x z

/-- The recovery equations only use moment indices in the stated range. -/
theorem momentSystem_of_moments_eq {n : ℕ} {x w y v c : Fin n → ℝ}
    (hm : ∀ k : ℕ, k < 2 * n → moment x w k = moment y v k)
    (hc : momentSystem x w c) : momentSystem y v c := by
  intro k
  calc
    (∑ j : Fin n, c j * moment y v (j.val + k.val)) =
        ∑ j : Fin n, c j * moment x w (j.val + k.val) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hm (j.val + k.val) (by omega)]
    _ = -moment x w (n + k.val) := hc k
    _ = -moment y v (n + k.val) := by rw [hm (n + k.val) (by omega)]

/-- Two models with `n` distinct nodes and nonzero weights and the same first
`2*n` moments have exactly the same monic support polynomial. -/
theorem nodePolynomial_eq_of_moments_eq {n : ℕ} {x w y v : Fin n → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hw : ∀ i, w i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hm : ∀ k : ℕ, k < 2 * n → moment x w k = moment y v k) :
    nodePolynomial x = nodePolynomial y := by
  obtain ⟨c, hc, _⟩ := existsUnique_momentSystem hx hw
  exact (monicFromCoeffs_eq_nodePolynomial hx hw hc).symm.trans
    (monicFromCoeffs_eq_nodePolynomial hy hv (momentSystem_of_moments_eq hm hc))

end

end FiniteMomentRank
