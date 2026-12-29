module

public import Sweep.RoundPair

/-! # Exponential upper tail for the number of independently marked inputs -/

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


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}




theorem spray_exp (hr : ∀ z, S.p z = r) :
    S.law.eval (fun y => Real.exp (#(marks y):ℝ)) ≤ Real.exp (2*r*Fintype.card α) := by
  let w (i : α) (b : Bool) := S.coin i b * Real.exp (flag (b = true))
  have he (y : Toss α) : Real.exp (#(marks y):ℝ) = ∏ i, Real.exp (flag (y i = true)) := by
    rw [← Real.exp_sum,← Spray.size]
    simp only [Spray.marked]
  simp only [Weighted.eval,Spray.law,he,← prod_mul_distrib]
  change (∑ y : Toss α, ∏ i, w i (y i)) ≤ _
  rw [← Fintype.prod_sum w]
  have hh (i) : (∑ b, w i b) ≤ Real.exp (2*r) := by
    have hp := (S.bounds i).1
    rw [hr] at hp
    simp [w,Spray.coin,flag,hr]
    linarith only [Real.add_one_le_exp (2*r),
      mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hp]
  refine (prod_le_prod₀ (s := univ) (fun i _ => sum_nonneg (s := univ) fun b _ =>
    show 0 ≤ w i b from mul_nonneg (S.pos _ _) (Real.exp_pos _).le) (fun i _ => hh i)).trans ?_
  rw [prod_const,card_univ,← Real.exp_nat_mul,mul_comm (Fintype.card α:ℝ)]

theorem spray_many (hr : ∀ z, S.p z = r) (u : ℝ) :
    S.law.event (fun y => u < (#(marks y):ℝ)) ≤ Real.exp (2*r*Fintype.card α-u) := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos u)
  rw [← Real.exp_add,add_sub_cancel]
  exact (S.law.markov (f := fun y => Real.exp (#(marks y):ℝ))
    (fun _ _ => (Real.exp_pos _).le)
    (fun _ _ h => Real.exp_le_exp.mpr h.le)).trans (spray_exp S hr)

theorem blended_many (hr : ∀ z, S.p z = r) (u : ℝ) :
    (blend ι S).event (fun a => u < (#(marks a.2):ℝ)) ≤ Real.exp (2*r*Fintype.card α-u) := by
  rw [Weighted.event_flag,blend,Weighted.paired_eval]
  exact (fair ι).law.eval_upper (fair ι).total fun _ _ => spray_many S hr u

end Mott.Wind.Resolvent
