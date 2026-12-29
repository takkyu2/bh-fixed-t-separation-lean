module

public import Sweep.TagBudget

/-! # Three errors for a rooted cycle with common reference potential -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch
variable {R L k n m d K : ℕ} [NeZero L] {r t h w β : ℝ}
    {x : Site L} {a b : Config (Site (width R)) k}

open Catalogue
variable {h' ε : ℝ}

theorem budget_bound {f g X : ℝ} (hb : 0 ≤ β) (hh : |h| ≤ 1/8) (hh' : |h'| ≤ 1/8)
    (hc : β * |h-h'| ≤ ε)
    (he : |f - allowance k r β * g| ≤ Real.exp (-(d:ℝ)) * allowance k r β * compareCost m β)
    (hg : |g-X| ≤ ε * localCost m d k) (hx : |X| ≤ 1) :
    |field k β h * f - field k β h' * allowance k r β * X| ≤ budget k m d r β ε := by
  have ha : |field k β h| ≤ Real.exp (β*k) := by
    rw [abs_of_pos (show 0 < field k β h from Real.exp_pos _)]
    exact field_le hb hh k
  have ha' : |allowance k r β| = allowance k r β := abs_of_pos (allowance_pos _ _ _)
  rw [show field k β h * f - field k β h' * allowance k r β * X =
    field k β h * (f - allowance k r β * g) +
    field k β h * allowance k r β * (g-X) + (field k β h - field k β h') * allowance k r β * X by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul,ha']
  refine le_trans (add_le_add (add_le_add (mul_le_mul ha he (abs_nonneg _) (Real.exp_pos _).le)
    (mul_le_mul (mul_le_mul_of_nonneg_right ha (allowance_pos _ _ _).le) hg
       (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (allowance_pos _ _ _).le)))
     (mul_le_mul (mul_le_mul_of_nonneg_right (field_gap hb hh hh' hc k)
       (allowance_pos _ _ _).le) hx (abs_nonneg _) ?_)) ?_
  · have := (mul_nonneg hb (abs_nonneg _)).trans hc
    unfold allowance
    positivity
  unfold budget
  exact le_of_eq (by ring)

end Mott.Tags

