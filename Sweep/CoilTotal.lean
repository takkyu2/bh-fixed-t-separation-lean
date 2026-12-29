module

public import Sweep.CoilPlan

/-! # Individual winding controlled by the unsplit physical current and one explicit failure event -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


open Sweep.Chain

variable {L Q : ℕ} {r : ℝ}

variable {s : α → Site L} {q₃ : Axis → α → ℝ} {J t : ℕ}

variable [NeZero L] {N m : ℕ} {R : ℝ}

open Spray

variable (S : Spray α)

theorem totalBill_mono (Q J N m t L : ℕ) (R f E : ℝ) {X Y : ℝ} (h : X ≤ Y) :
    totalBill Q J N m t L R f X E ≤ totalBill Q J N m t L R f Y E := by
  have := price_pos Q J N
  unfold totalBill
  gcongr

theorem total_estimate (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (hg : sizing L Q J N m t R)
    {X : ℝ} (hX : 0 ≤ X) (hY : Crowded s Q → chargeMass s q₃ univ ≤ X) (i : Axis) :
    (fair ι).law.eval (fun c => self (q₃ i) (D.run c)) ≤
      (Q * (L:ℝ)^3 * r + 1) * totalBill Q J N m t L R (flow (q₃ i) univ) X
        (failureLoss D S r s Q m) := by
  have hl := totalBill_lower Q J N m t L R (flow (q₃ i) univ) hX (loss_pos D S hp s Q m)
  refine (overhead_bound D S hs _).trans ?_
  by_cases hq : Crowded s Q
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (marked_factor S hr hp hq)
      ((loss_pos D S hp s Q m).trans hl))
    refine mul_le_mul_of_nonneg_left ?_ (overhead_pos S).le
    rw [failureLoss,ite_eq_left hq]
    obtain ⟨hJ,hn,hl',hm,hQ,ht,ht',hR,hL,ha⟩ := hg
    have he := (actual_bill D S hs hb hr hp hu hf hJ hn hl' hm hq hQ ht ht' hR hL ha i).trans
      (totalBill_mono _ _ _ _ _ _ _ _ _ (hY hq))
    have hw : 0 ≤ currentSquare D S (q₃ i) := Weighted.eval_nonneg _ fun _ _ => sq_nonneg _
    have hv : 0 ≤ arcSecond D S (q₃ i) := Weighted.eval_nonneg _ fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hw,hv,he]
  refine le_trans ?_ (le_mul_of_one_le_left ((loss_pos D S hp s Q m).trans hl)
    (le_add_of_nonneg_left (by positivity)))
  refine le_trans ?_ hl
  rw [failureLoss,ite_eq_right hq,mul_comm (worst r _)]
  exact mul_le_mul_of_nonneg_left (over_renewal D S hs hb hr hp hu
    (fun z => (hf.2 i (fun _ => false) z).1)) (overhead_pos S).le

theorem uniform_total (hb : D.Built) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (hg : sizing L Q J N m t R) (i : Axis) :
    (fair ι).law.eval (fun c => self (q₃ i) (D.run c)) ≤
      (Q * (L:ℝ)^3 * r + 1) * totalBill Q J N m t L R (flow (q₃ i) univ)
        (chargeMass s q₃ univ) (failureLoss D (uniformPins α hp hu) r s Q m) :=
  total_estimate D _ (covers_all D hp hu) hb (fun _ => rfl) hp hu hf hg
    (charge_pos _ _ _) (fun _ => le_rfl) i

end Mott.Wind.Resolvent
