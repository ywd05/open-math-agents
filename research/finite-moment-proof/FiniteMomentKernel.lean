import FiniteMomentRank

/-!
# Exact kernel of a finite positive moment matrix

A coefficient vector is in the kernel precisely when its polynomial vanishes
at every atom. Distinctness of the nodes is not needed for this equivalence.
-/

set_option autoImplicit false
open scoped BigOperators

namespace FiniteMomentRank

theorem hankelMatrix_mulVec_eq_zero_iff {n m : ℕ} {x w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (c : Fin m → ℝ) :
    (hankelMatrix x w m).mulVec c = 0 ↔
      ∀ i, ∑ j, c j * x i ^ j.val = 0 := by
  rw [hankelMatrix_eq_gram (fun i => (hw i).le)]
  change c ∈ LinearMap.ker
      ((weightedPowerMatrix x w m).transpose * weightedPowerMatrix x w m).mulVecLin ↔ _
  rw [Matrix.ker_mulVecLin_transpose_mul_self]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff,
    Matrix.mulVec, dotProduct, Pi.zero_apply, weightedPowerMatrix,
    mul_assoc, ← Finset.mul_sum]
  constructor
  · intro h i
    have hzero := (mul_eq_zero.mp (h i)).resolve_left
      (Real.sqrt_ne_zero'.mpr (hw i))
    simpa only [mul_comm] using hzero
  · intro h i
    have hzero : (∑ j, x i ^ j.val * c j) = 0 := by
      simpa only [mul_comm] using h i
    rw [hzero, mul_zero]

end FiniteMomentRank
