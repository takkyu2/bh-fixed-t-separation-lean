module

public import Sweep.CloseData
public import Sweep.BagCut

/-! # A common summable envelope for changes of fugacity and spatial restrictions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

open Catalogue
variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {t h h' : ℝ} {G : Vicinity S}
  {p : Film S K n m} {D : Finset (Cell S m)} {x : Cell S m} {r : Cell S m → ℝ}
  {R ε : ℝ}

theorem Dilute.margins (H : Dilute G K n m B t) (hh : |h| ≤ 1/8)
    (p : Film S K n m) :
    closedW B h t p * Real.exp (3 * |(excess p:ℝ)|) ≤
      closedW B (-3/8) t p + closedW B (3/8) t p := by
  have hb := H.beta
  rcases le_total (excess p : ℝ) 0 with hq|hq
  · refine le_trans ?_ (le_add_of_nonneg_right (H.nonneg _ _))
    rw [closed_shift B h (-3/8),abs_of_nonpos hq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (H.nonneg _ _)
    have ha : elapsed n m t * (-3 / 8 - h) ≤ -3 := by
      nlinarith [(abs_le.mp hh).1]
    nlinarith [mul_le_mul_of_nonpos_right ha hq]
  · refine le_trans ?_ (le_add_of_nonneg_left (H.nonneg _ _))
    rw [closed_shift B h (3/8),abs_of_nonneg hq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (H.nonneg _ _)
    exact mul_le_mul_of_nonneg_right (by nlinarith [(abs_le.mp hh).2]) hq

theorem Dilute.shielded (H : Dilute G K n m B t) (hh : |h| ≤ 1/8) (hk : |h'| ≤ 1/8)
    (D : Finset (Cell S m)) :
    (catalog G K n m).Narrow
      (shield (closedW B h t) ((catalog G K n m).confine D (closedW B h' t)) excess)
      excess := by
  let F := catalog G K n m
  refine F.narrow_of_light H.hood (fun p => mul_nonneg
    ((H.nonneg h p).trans (le_max_left _ _)) (qcost_pos _).le)
    (H.small (-3/8) (by norm_num)) (H.small (3/8) (by norm_num)) ?_
  intro p
  have hs : qcost (excess p) ≤ Real.exp |(excess p:ℝ)| := by
    unfold qcost; linarith [Real.add_one_le_exp |(excess p:ℝ)|]
  unfold shield
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs (Real.exp_pos (2*|(excess p:ℝ)|)).le)
    ((H.nonneg h p).trans (le_max_left _ _))).trans ?_
  rw [← Real.exp_add,show |(excess p:ℝ)| + 2*|(excess p:ℝ)| = 3*|(excess p:ℝ)| by ring,
    max_mul_of_nonneg _ _ (Real.exp_pos _).le]
  exact max_le (H.margins hh p)
    ((mul_le_mul_of_nonneg_right (F.confine_le (H.nonneg _) D p)
      (Real.exp_pos _).le).trans (H.margins hk p))

end Mott

