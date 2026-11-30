import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify

namespace RootCountBudget

/-- Gain ten for the unweighted class-two exponent, before division by two. -/
theorem integer_budget (d s : ℤ) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    27 * (2 + s * (d^2+d)) + 20 * (d+s)^2 ≤
      54 * (d^2-d+s^2-s) + 4 * (d+s)^3 + 54 * (d+s+1) := by
  have hcubic := mul_nonneg (sq_nonneg (d-2*s))
    (show 0 ≤ 4*d+s by linarith)
  have hquad := add_nonneg
    (mul_nonneg (show (0:ℤ) ≤ 34 by decide) (sq_nonneg (d-s)))
    (mul_nonneg hd hs)
  nlinarith only [hcubic, hquad]

/-- The corresponding natural-number budget for the quadratic-form parameter count. -/
theorem natural_budget (d s a : ℕ) (ha : 2*a = d^2+d) :
    27*(1+s*a)+10*(d+s)^2 ≤
      27*(d*(d-1)+s*(s-1))+2*(d+s)^3+27*(d+s+1) := by
  have h := integer_budget (d:ℤ) (s:ℤ) (Int.natCast_nonneg d) (Int.natCast_nonneg s)
  have hd : (d:ℤ)*((d-1:ℕ):ℤ) = (d:ℤ)^2-d := by
    cases d with
    | zero => norm_num
    | succ d => push_cast; ring1
  have hs : (s:ℤ)*((s-1:ℕ):ℤ) = (s:ℤ)^2-s := by
    cases s with
    | zero => norm_num
    | succ s => push_cast; ring1
  have ha' : (2:ℤ)*a = (d:ℤ)^2+d := by exact_mod_cast ha
  have hsa := congrArg (fun z : ℤ => (s:ℤ)*z) ha'
  have hz : ((27*(1+s*a)+10*(d+s)^2:ℕ):ℤ) ≤
      ((27*(d*(d-1)+s*(s-1))+2*(d+s)^3+27*(d+s+1):ℕ):ℤ) := by
    push_cast
    rw [hd, hs]
    nlinarith
  exact_mod_cast hz

end RootCountBudget
