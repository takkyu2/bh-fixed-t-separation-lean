module

public import Sweep.PinEnergy

/-! # Second-moment identity for arbitrary real rewards and any retained pin set -/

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


theorem second (hb : D.Built) (hc : mesh (D.run c) P = B) (q : α → ℝ) :
    chance D B P * energy D B P q =
      (fair ι).law.eval fun a =>
        flag (mesh (D.run a) P = B) * (∑ z ∈ P, arc (D.run a) P q z ^ 2) +
          2 * lost (D.run a) B P q ^ 2 := by
  have hp := chance_pos D hc
  have hw (z : α) :
      chance D B P * (2 * q z * cut P (field D B P q) z + q z ^ 2) =
        (fair ι).law.eval (fun a => pay (D.run a) B P q z) := by
    rw [mul_add,mul_left_comm,← cut_eval,mul_div_cancel₀ _ hp.ne']
    unfold pay
    rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul,mul_comm (chance _ _ _)]
    rfl
  rw [energy_formula D hb hc q, mul_sum, sum_congr rfl (fun z _ => hw z),
    ← Weighted.eval_sum _ B (fun z a => pay (D.run a) B P q z)]
  exact Weighted.eval_congr _ fun a _ => sum_pay _ _ _ _

theorem second_le (hb : D.Built) (hc : mesh (D.run c) P = B) (q : α → ℝ) :
    2 * (fair ι).law.eval (fun a => lost (D.run a) B P q ^ 2) ≤
      chance D B P * energy D B P q := by
  rw [second D hb hc q,← Weighted.eval_mul]
  exact Weighted.eval_mono _ fun a _ => le_add_of_nonneg_left
    (mul_nonneg (flag_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))

end Mott.Wind.Resolvent
