module

public import Sweep.ReserveHoles

/-! # Uniform regularity using only vacancies outside the observed region -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

open Catalogue
variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {t h h' : ℝ} {G : Vicinity S} {v : ℝ}
  {T : Finset (Cell S m)} {f : Finset (Film S K n m) → ℝ}
  {R : Finset (Film S K n m)}

theorem Dilute.reserve_regular (H : Dilute G K n m B t) (hh : |h| ≤ 1/8)
    (hz : (catalog G K n m).mean (closedW B h t) (fun p => (excess p : ℝ)) univ = 0)
    (hv : 0 < v) (hv' : v^2 = Fintype.card S)
    (hr : R ⊆ defects n m (0 : Fin (K+1))) (hR : Fintype.card S ≤ 2 * #R) :
    let F := catalog G K n m
    let w := closedW B h t
    (F.law (H.nonneg h) univ).Regular (Catalogue.charge excess)
      (Catalogue.count R) (F.avail w univ R) (2 * comparisonScale m (elapsed n m t)) v
      (F.mean w (Catalogue.mark R) univ) := by
  intro F w
  have hh' : |h| ≤ 3/8 := by linarith
  have hk : (0:Fin (K+1)).val ≠ 1 := by simp
  have hc := (defects_candidates (n := n) H.hood H.diag hh' H.step hk).restrict hr
  have hm := F.small_mark H.hood (H.nonneg _) (H.small _ hh') R
  have hn : (#R:ℝ) ≤ v^2 := by
    rw [hv']
    exact Nat.cast_le.mpr ((card_le_card hr).trans_eq (defects_card hk))
  have hd : 9 * ((m+1:ℕ):ℝ) ≤ 2 * comparisonScale m (elapsed n m t) := by
    unfold comparisonScale
    linarith [Real.exp_pos (elapsed n m t),Nat.cast_nonneg (α := ℝ) (m+1)]
  refine F.regular_charge (H.nonneg h) hc ?_ (H.qsmall hh) hm hz hv hn hd ?_ ?_
  · intro p hp; rw [defect_charge (hr hp)]; simp
  · rw [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← hv']
    unfold comparisonScale
    linarith only [mul_nonneg (Real.exp_pos (elapsed n m t)).le (sq_nonneg v),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (m+1)) (sq_nonneg v)]
  · have h₀ : v^2 ≤ 2 * (#R:ℝ) := by rw [hv']; exact_mod_cast hR
    refine h₀.trans ?_
    calc
      _ = 2 * Real.exp (elapsed n m t) *
          (#R * Real.exp (-elapsed n m t)) := by
        rw [Real.exp_neg]; field_simp
      _ ≤ _ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
          (by positivity)) zero_le_two) (H.reserve_mean hh hr) (by positivity)
          (mul_nonneg zero_le_two (zero_le_one.trans (scale_one _ _)))

end Mott
