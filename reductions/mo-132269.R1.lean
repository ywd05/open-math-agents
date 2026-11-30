import OMAStatements.S_mo_132269

/-!
Decompose the evaluation into the analytic series-to-integral identity,
the elementary integral evaluation, and two separate exact normalization
identities. The compact integral formula follows the MathOverflow answer
at https://mathoverflow.net/questions/132269 (Vladimir Reshetnikov).
The series convergence route is suggested by the earlier team plans.
-/

namespace OMA.R_mo_132269_R1

open Filter Topology MeasureTheory

/-- Analytic endpoint identity for the Gamma series. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, OMA.S_mo_132269.term n) atTop
    (𝓝 (Real.Gamma (1 / 4) / 4 *
      (∫ t in (0 : ℝ)..1, ((1 + t) ^ (-(5 / 4) : ℝ) - 1) / t)))

/-- Evaluate the integral in its compact elementary form. -/
def H2 : Prop :=
  (∫ t in (0 : ℝ)..1, ((1 + t) ^ (-(5 / 4) : ℝ) - 1) / t) =
    2 * (8 : ℝ) ^ ((1 : ℝ) / 4) - 4 -
    2 * Real.log (1 + (2 : ℝ) ^ ((1 : ℝ) / 4)) -
    Real.log (1 + Real.sqrt 2) + 3 * Real.log 2 +
    2 * Real.arctan ((2 : ℝ) ^ ((1 : ℝ) / 4)) - Real.pi / 2

/-- Exact logarithmic normalization. -/
def H3 : Prop :=
  Real.log ((24 * Real.sqrt (69708 + 49291 * Real.sqrt 2) +
    3168 * Real.sqrt 2 + 4481) / 4096) =
    8 * Real.log (1 + (2 : ℝ) ^ ((1 : ℝ) / 4)) +
    4 * Real.log (1 + Real.sqrt 2) - 12 * Real.log 2

/-- Exact arctangent normalization, including its principal branch. -/
def H4 : Prop :=
  Real.arctan (24 * Real.sqrt (49291 * Real.sqrt 2 - 13260) / 6913) =
    8 * Real.arctan ((2 : ℝ) ^ ((1 : ℝ) / 4)) - 2 * Real.pi

theorem main : H1 → H2 → H3 → H4 → (type_of% @OMA.S_mo_132269.main) := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  rw [h2] at h1
  have heq : Real.Gamma (1 / 4) / 4 *
      (2 * (8 : ℝ) ^ ((1 : ℝ) / 4) - 4 -
        2 * Real.log (1 + (2 : ℝ) ^ ((1 : ℝ) / 4)) -
        Real.log (1 + Real.sqrt 2) + 3 * Real.log 2 +
        2 * Real.arctan ((2 : ℝ) ^ ((1 : ℝ) / 4)) - Real.pi / 2) =
      OMA.S_mo_132269.closedForm := by
    unfold OMA.S_mo_132269.closedForm
    rw [h3, h4]
    ring
  rw [heq] at h1
  exact h1

end OMA.R_mo_132269_R1
