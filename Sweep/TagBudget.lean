module

public import Sweep.TagAverage
public import Sweep.TagTransport
public import Sweep.PatchCenter
public import Sweep.LocalEstimate

/-! # Dependence of the extracted cycle on the auxiliary chemical potential -/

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

def localCost (m d k : ℕ) :=
  (2:ℝ)^((m+1)*(width d)^3) * (qcost (-(k:ℤ)) * Real.exp d)

def budget (k m d : ℕ) (r β ε : ℝ) :=
  Real.exp (β*k) * allowance k r β * (Real.exp (-(d:ℝ))*compareCost m β + ε*(localCost m d k + k))

theorem field_le (hb : 0 ≤ β) (hh : |h| ≤ 1/8) (k : ℕ) :
    field k β h ≤ Real.exp (β*k) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hb (by linarith [(abs_le.mp hh).2])) (Nat.cast_nonneg _)

theorem field_side (hb : 0 ≤ β) (hh : |h| ≤ 1/8)
    (hc : β * |h-h'| ≤ ε) (k : ℕ) :
    field k β h - field k β h' ≤ Real.exp (β*k) * (ε * k) := by
  have hn : 0 ≤ ε := (mul_nonneg hb (abs_nonneg _)).trans hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (field_le hb hh k) (by positivity))
  have hu := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (le_abs_self (h-h')) hb).trans hc) (Nat.cast_nonneg (α := ℝ) k)
  have hh' := Real.add_one_le_exp (β * (1/2+h') * k - β * (1/2+h) * k)
  have hf : field k β h * (1 - ε*k) ≤ field k β h' := by
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at hh'
    unfold field
    refine le_trans ?_ hh'
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  linarith

theorem field_gap (hb : 0 ≤ β) (hh : |h| ≤ 1/8) (hh' : |h'| ≤ 1/8)
    (hc : β * |h-h'| ≤ ε) (k : ℕ) :
    |field k β h - field k β h'| ≤ Real.exp (β*k) * (ε * k) := by
  rw [abs_sub_le_iff]
  exact ⟨field_side hb hh hc k,field_side hb hh' (by rwa [abs_sub_comm]) k⟩

end Mott.Tags

