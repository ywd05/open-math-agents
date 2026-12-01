import FiniteMomentRank
import FiniteMomentKernel
import FiniteMomentRecovery
import FiniteMomentWeights
import FiniteMomentIdentification

/-!
# Explicit final statements

The conclusions below spell out the sums rather than accepting an abstract
target proposition. The recovery statement compares models with the same
known number of distinct nodes. All dimensions, including zero, are allowed.
-/

set_option autoImplicit false
open scoped BigOperators

namespace ProofContract

theorem complete_rank_and_psd (n m : ℕ) (x w : Fin n → ℝ)
    (hx : Function.Injective x) (hw : ∀ i, 0 < w i) :
    Matrix.rank (fun j k : Fin m => ∑ i, w i * x i ^ (j.val + k.val)) = min m n ∧
      Matrix.PosSemidef (fun j k : Fin m => ∑ i, w i * x i ^ (j.val + k.val)) := by
  exact ⟨FiniteMomentRank.hankelMatrix_rank hx hw,
    FiniteMomentRank.hankelMatrix_posSemidef (fun i => (hw i).le)⟩

theorem complete_polynomial_recovery (n : ℕ) (x w : Fin n → ℝ)
    (hx : Function.Injective x) (hw : ∀ i, 0 < w i) :
    ∃! c : Fin n → ℝ,
      (∀ k : Fin n,
        (∑ j : Fin n, c j * (∑ i, w i * x i ^ (j.val + k.val))) =
          -(∑ i, w i * x i ^ (n + k.val))) ∧
      (∀ z : ℝ, z ^ n + ∑ j : Fin n, c j * z ^ j.val = 0 ↔ ∃ i, z = x i) := by
  have hw' : ∀ i, w i ≠ 0 := fun i => ne_of_gt (hw i)
  obtain ⟨c, hc, hu⟩ := FiniteMomentRank.existsUnique_momentSystem hx hw'
  refine ⟨c, ⟨hc, ?_⟩, ?_⟩
  · intro z
    simpa only [FiniteMomentRank.eval_monicFromCoeffs] using
      FiniteMomentRank.recoveredPolynomial_roots hx hw' hc z
  · intro d hd
    exact hu d hd.1

theorem complete_model_identification (n : ℕ) (x w y v : Fin n → ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (hm : ∀ k : ℕ, k < 2 * n →
      (∑ i, w i * x i ^ k) = ∑ i, v i * y i ^ k) :
    ∃ e : Fin n ≃ Fin n, (∀ i, x i = y (e i)) ∧ (∀ i, w i = v (e i)) := by
  obtain ⟨e, he, hwv⟩ := FiniteMomentRank.finite_moment_identification hx hy
    (fun i => ne_of_gt (hw i)) (fun i => ne_of_gt (hv i)) hm
  exact ⟨e, he, fun i => congrFun hwv i⟩

end ProofContract
