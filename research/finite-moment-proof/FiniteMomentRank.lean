import Mathlib

/-!
# Rank of the Hankel moment matrix of a finite positive atomic measure

For pairwise distinct real nodes `x i` and strictly positive weights `w i`, the
`m × m` Hankel matrix of moments has rank `min m n`, where `n` is the number of
nodes. The proof includes the empty cases `m = 0` and `n = 0` without exceptions.

The proof factors the moment matrix as a weighted Vandermonde Gram matrix.
A square Vandermonde minor gives the matching lower bound on the rank.
This is a classical finite-dimensional linear-algebra theorem, not a claimed
solution of an open problem.
-/

set_option autoImplicit false

open scoped BigOperators

namespace FiniteMomentRank

noncomputable section

/-- The rectangular matrix evaluating the first `m` monomials at `n` nodes. -/
def powerMatrix {n : ℕ} (x : Fin n → ℝ) (m : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j => x i ^ j.val

/-- Every rectangular Vandermonde matrix on distinct nodes has maximal rank. -/
theorem powerMatrix_rank {n m : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) : (powerMatrix x m).rank = min m n := by
  let k := min m n
  let r : Fin k → Fin n := Fin.castLE (min_le_right m n)
  let c : Fin k → Fin m := Fin.castLE (min_le_left m n)
  have hr : Function.Injective r := Fin.castLE_injective _
  have hminor : (powerMatrix x m).submatrix r c =
      Matrix.vandermonde (fun i => x (r i)) := rfl
  have hdet : (Matrix.vandermonde (fun i => x (r i))).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (hx.comp hr)
  have hrank : ((powerMatrix x m).submatrix r c).rank = k := by
    rw [hminor]
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  apply le_antisymm
  · exact le_min (Matrix.rank_le_width _) (Matrix.rank_le_height _)
  · calc
      min m n = ((powerMatrix x m).submatrix r c).rank := hrank.symm
      _ ≤ (powerMatrix x m).rank := Matrix.rank_submatrix_le _ r c

/-- The positive square-root weighted evaluation matrix. -/
def weightedPowerMatrix {n : ℕ} (x w : Fin n → ℝ) (m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ :=
  fun i j => Real.sqrt (w i) * x i ^ j.val

/-- Row scaling by strictly positive square roots preserves maximal rank. -/
theorem weightedPowerMatrix_rank {n m : ℕ} {x w : Fin n → ℝ}
    (hx : Function.Injective x) (hw : ∀ i, 0 < w i) :
    (weightedPowerMatrix x w m).rank = min m n := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => Real.sqrt (w i)
  have hD : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Real.sqrt_ne_zero'.mpr (hw i)
  have hfactor : weightedPowerMatrix x w m = D * powerMatrix x m := by
    ext i j
    simp only [D, Matrix.diagonal_mul, weightedPowerMatrix, powerMatrix]
  rw [hfactor, Matrix.rank_mul_eq_right_of_det_ne_zero D _ hD]
  exact powerMatrix_rank hx

/-- The Hankel matrix of the moments of the finite positive atomic measure. -/
def hankelMatrix {n : ℕ} (x w : Fin n → ℝ) (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun j k => ∑ i, w i * x i ^ (j.val + k.val)

/-- The moment matrix is the Gram matrix of weighted monomial evaluations. -/
theorem hankelMatrix_eq_gram {n m : ℕ} {x w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    hankelMatrix x w m =
      (weightedPowerMatrix x w m).transpose * weightedPowerMatrix x w m := by
  ext j k
  simp only [hankelMatrix, Matrix.mul_apply, Matrix.transpose_apply, weightedPowerMatrix]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]
  calc
    w i * (x i ^ j.val * x i ^ k.val) =
        (Real.sqrt (w i) * Real.sqrt (w i)) * (x i ^ j.val * x i ^ k.val) := by
      rw [Real.mul_self_sqrt (hw i)]
    _ = Real.sqrt (w i) * x i ^ j.val * (Real.sqrt (w i) * x i ^ k.val) := by ring

/-- Main theorem: `n` distinct atoms with positive weights give moment rank `min m n`. -/
theorem hankelMatrix_rank {n m : ℕ} {x w : Fin n → ℝ}
    (hx : Function.Injective x) (hw : ∀ i, 0 < w i) :
    (hankelMatrix x w m).rank = min m n := by
  rw [hankelMatrix_eq_gram (fun i => (hw i).le), Matrix.rank_transpose_mul_self]
  exact weightedPowerMatrix_rank hx hw

/-- Expanded formulation of the same theorem, without auxiliary matrix definitions. -/
theorem finite_positive_moment_rank (n m : ℕ) (x w : Fin n → ℝ)
    (hx : Function.Injective x) (hw : ∀ i, 0 < w i) :
    Matrix.rank (fun j k : Fin m => ∑ i, w i * x i ^ (j.val + k.val)) = min m n :=
  hankelMatrix_rank hx hw

/-- Nonnegative weights always give a positive semidefinite moment matrix. -/
theorem hankelMatrix_posSemidef {n m : ℕ} {x w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (hankelMatrix x w m).PosSemidef := by
  rw [hankelMatrix_eq_gram hw]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (weightedPowerMatrix x w m)

/-- In the square case the Hankel matrix has the usual Vandermonde factorization. -/
theorem hankelMatrix_eq_vandermonde {n : ℕ} (x w : Fin n → ℝ) :
    hankelMatrix x w n =
      (Matrix.vandermonde x).transpose * Matrix.diagonal w * Matrix.vandermonde x := by
  ext j k
  change (∑ i, w i * x i ^ (j.val + k.val)) =
    ∑ i, ((Matrix.vandermonde x).transpose * Matrix.diagonal w) j i *
      Matrix.vandermonde x i k
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply, pow_add]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The square Hankel determinant is the product of the weights times the
squared Vandermonde determinant. No positivity assumption is needed here. -/
theorem hankelMatrix_det {n : ℕ} (x w : Fin n → ℝ) :
    (hankelMatrix x w n).det = (∏ i, w i) * (Matrix.vandermonde x).det ^ 2 := by
  rw [hankelMatrix_eq_vandermonde, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal]
  ring

/-- Distinct nodes and positive weights make the square moment determinant positive. -/
theorem hankelMatrix_det_pos {n : ℕ} {x w : Fin n → ℝ}
    (hx : Function.Injective x) (hw : ∀ i, 0 < w i) :
    0 < (hankelMatrix x w n).det := by
  rw [hankelMatrix_det]
  exact mul_pos (Finset.prod_pos fun i _ => hw i)
    (sq_pos_of_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hx))

/-- The square moment matrix has nonzero determinant, including the empty case. -/
theorem hankelMatrix_det_ne_zero {n : ℕ} {x w : Fin n → ℝ}
    (hx : Function.Injective x) (hw : ∀ i, 0 < w i) :
    (hankelMatrix x w n).det ≠ 0 :=
  ne_of_gt (hankelMatrix_det_pos hx hw)

/-- The square moment matrix is invertible. -/
theorem hankelMatrix_isUnit {n : ℕ} {x w : Fin n → ℝ}
    (hx : Function.Injective x) (hw : ∀ i, 0 < w i) :
    IsUnit (hankelMatrix x w n) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  exact isUnit_iff_ne_zero.mpr (hankelMatrix_det_ne_zero hx hw)

/-- The square moment matrix is positive definite. -/
theorem hankelMatrix_posDef {n : ℕ} {x w : Fin n → ℝ}
    (hx : Function.Injective x) (hw : ∀ i, 0 < w i) :
    (hankelMatrix x w n).PosDef :=
  (hankelMatrix_posSemidef (fun i => (hw i).le)).posDef_iff_det_ne_zero.mpr
    (hankelMatrix_det_ne_zero hx hw)

/-- Explicit zero-size boundary: an empty square matrix has rank zero. -/
theorem hankelMatrix_zero_size_rank {n : ℕ} (x w : Fin n → ℝ) :
    (hankelMatrix x w 0).rank = 0 :=
  Nat.eq_zero_of_le_zero (Matrix.rank_le_width _)

/-- Explicit empty-support boundary: every moment matrix then has rank zero. -/
theorem hankelMatrix_no_atoms_rank (m : ℕ) (x w : Fin 0 → ℝ) :
    (hankelMatrix x w m).rank = 0 := by
  have hzero : hankelMatrix x w m = 0 := by
    ext j k
    simp [hankelMatrix]
  rw [hzero, Matrix.rank_zero]

end

end FiniteMomentRank
