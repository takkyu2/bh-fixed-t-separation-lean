module

public import Sweep.GatherSmall

/-! # All loop powers from at most logarithmically many arc probes -/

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


open Spray

variable (S : Spray α)

variable {r η : ℝ} {n k : ℕ}


theorem missed_charges (hr : ∀ z, S.p z = 16*η) (hp : 0 < η) (hu : 16*η ≤ 1/2)
    (hn : 1 ≤ (2:ℝ)^n*η) (f : Perm α) (q : α → ℝ) :
    S.law.eval (fun a => removedPower f (marks a) q) ≤
      1/4 * self q f + 8*∑ j ∈ sprayGrid η n, meanPacket (scale univ j) f q := by
  have hh (a : Toss α) :
      removedPower f (marks a) q = ∑ C ∈ loops f, flag (Disjoint C (marks a)) * cost q C := by
    simp [removedPower,dark,sum_filter,flag,ite_mul]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := sprayGrid η n) fun j _ => soloSum_le (scale univ j) f q) (by norm_num)))
  simp only [hh,Weighted.eval_sum,Weighted.eval_right,soloSum,self]
  rw [sum_comm (s := sprayGrid _ _),mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun C hc => ?_
  rw [← mul_sum,mul_left_comm,mul_comm (cost q C),← add_mul]
  exact mul_le_mul_of_nonneg_right (miss_weight S hr hp hu hn hc) (cost_nonneg _ _)

theorem gather_grid (hr : ∀ z, S.p z = 16*η) (hp : 0 < η) (hu : 16*η ≤ 1/2)
    (hn : 1 ≤ (2:ℝ)^n*η) (f : Perm α) (q : α → ℝ) :
    self q f ≤ 2*overhead S * meanPacket S f q +
      32*∑ j ∈ sprayGrid η n, meanPacket (scale univ j) f q := by
  linarith only [mean_gap S f q,missed_charges S hr hp hu hn f q]

theorem grid_count (η : ℝ) (n : ℕ) : (#(sprayGrid η n):ℝ) ≤ n+1 := by
  have h : #(sprayGrid η n) ≤ n+1 :=
    (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  exact_mod_cast h

theorem mean_square (f : Perm α) (q : α → ℝ) :
    meanPacket S f q ^ 2 ≤ S.law.eval (fun a => arcPower f (marks a) q ^ 2) := by
  let m := meanPacket S f q
  have hh := S.law.eval_mono fun a _ =>
    (show 2*m * arcPower f (marks a) q - m^2 ≤ arcPower f (marks a) q ^ 2 by
      linarith only [sq_nonneg (m-arcPower f (marks a) q)])
  rw [Weighted.eval_sub,Weighted.eval_mul,Weighted.eval_const,S.total,mul_one] at hh
  change 2*m*m-m^2 ≤ _ at hh
  change m^2 ≤ _
  linarith only [hh]

end Mott.Wind.Resolvent
