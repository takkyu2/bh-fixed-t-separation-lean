module

public import Sweep.ChargeLocal

/-! # Changing the boundary of a dilute gas changes its local charge exponentially little -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Catalogue
set_option synthInstance.maxSize 512

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω] [Fintype V]
  {F : Catalogue V Ω} {w w' : Ω → ℝ} {Q : Ω → ℤ}
  {D E T S : Finset V} {A : Finset Ω} {p : Ω} {x : V}

variable {r : V → ℝ} {R : ℝ}

namespace Close
variable (h : F.Close w (F.confine D w) Q (F.freeLevel w) (F.freeLevel (F.confine D w)) r
    (Real.exp (-R)))
include h

theorem cell (hD : ∀ x, r x ≤ R → x ∈ D) (hx : r x = 0) :
    |F.localMean w univ (F.atCell Q x) - F.localMean w D (F.atCell Q x)| ≤
      Real.exp (-R) := by
  rw [← F.confine_mean D,F.cell_formula h.left,F.cell_formula h.right,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun p hp => h.charge_piece hD hx hp).trans ?_)
  rw [← mul_sum]
  exact mul_le_of_le_one_right (Real.exp_pos _).le ((h.narrow _ _).trans (by norm_num))

end Close
end Mott.Catalogue

namespace Mott

open Catalogue
variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {t h h' : ℝ} {G : Vicinity S}
  {p : Film S K n m} {D : Finset (Cell S m)} {x : Cell S m} {r : Cell S m → ℝ}
  {R ε : ℝ}

theorem Dilute.cell_bound (H : Dilute G K n m B t) (hh : |h| ≤ 1/8)
    (hr : (catalog G K n m).Profile r) (hr' : ∀ x, 0 ≤ r x)
    (hd : ∀ x, r x ≤ R → x ∈ D) (hx : r x = 0) :
    let F := catalog G K n m
    |F.localMean (closedW B h t) univ (F.atCell excess x) -
      F.localMean (closedW B h t) D (F.atCell excess x)| ≤ Real.exp (-R) := by
  let F := catalog G K n m
  let w : Film S K n m → ℝ := closedW B h t
  let w' := F.confine D w
  have hw : ∀ p, 0 ≤ w p := H.nonneg h
  have hw' : ∀ p, 0 ≤ w' p := F.confine_nonneg hw _
  have he := (Real.exp_pos (-R)).le
  have h₀ : F.Close w w' excess (F.freeLevel w) (F.freeLevel w') r (Real.exp (-R)) :=
    ⟨hw,hw',H.shielded hh hh _,fun _ => (inv_pos.mpr (F.partition_pos hw _)).le,
      fun _ => (inv_pos.mpr (F.partition_pos hw' _)).le,F.free_unit hw' _,he,
      fun k => by
        rw [F.free_unit hw,sub_self,abs_zero]
        exact mul_nonneg he (qcost_pos _).le,hr,fun _ hp _ hz =>
        H.mismatch h h hr hr' hd (by simpa only [sub_self,abs_zero,mul_zero] using he) le_rfl hp hz⟩
  exact h₀.cell hd hx

end Mott

