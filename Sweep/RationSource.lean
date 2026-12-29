module

public import Sweep.RationCube

/-! # The local source term and the finite-range expression for half the bill -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 250000000000

variable {d₀ b j C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {x : Scene τ L K n m d}

variable {hd : width R ≤ L} {q : ℕ} {B : ℝ} {f : Spatial.Survey R K n m → ℝ}

open Spatial.Bands

open Weighted
variable {W : Weighted (Spatial.Survey R K n m)} {G : Root τ L K n m d → Prop}
  {hd₁ : width k ≤ L} {hd₂ : width D ≤ L} {F : Root τ L K n m d → ℝ}
  {δ ε : ℝ}

variable {c z : ℝ} (U : P.Potential n)


def rebate (n : ℕ) (i : Axis) (u : Site L) (y : Root τ L K n m d) :=
  P.density i (P.sourceAt n i) (slid u y) / 2

def revenue (n : ℕ) (i : Axis) (b : ℕ) (u : Site L) (y : Root τ L K n m d) :=
  P.taskAt (P.answer n i) i b u y - P.rebate n i u y

theorem rebate_count (i : Axis) (u : Site L) (y : Root τ L K n m d) :
    |P.rebate n i u y| ≤ P.load (slid u y) := by
  obtain ⟨v,x⟩ := y
  rw [rebate,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans ?_
  change |P.density i (P.sourceAt n i) (v+u,x)| ≤ _
  rw [density]
  split
  · rename_i hx
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b:=∑ _y ∈ univ.filter (fun y => P.site x y = v+u), (1:ℝ))
      (sum_le_sum fun z _ => ?_) ?_
    · rw [sourceAt,ite_eq_left hx,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (P.drive_bound x i z)).trans (P.drive_bound x i z)
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (P.recover_count hx (v+u))
  rw [abs_zero]
  positivity

theorem rebate_eval (n : ℕ) (i : Axis) (u : Site L) :
    (P.root n).eval (P.rebate n i u) = P.mass (P.sourceAt n i)/2 := by
  unfold rebate
  rw [eval_div,P.slide_eval,← work,P.work_sum,mass]
  refine congrArg (· / 2) (eval_congr _ fun x _ => ?_)
  by_cases hx : P.regular x
  · simp [square,sourceAt,hx,pow_two]
  simp [square,sourceAt,hx]

theorem revenue_sum (n : ℕ) (i : Axis) (u : Site L) :
    (P.root n).eval (P.revenue n i b u) = P.coreBill n i/2 -
      P.pair (broad b (P.current i)) (P.baseValue (P.answer n i)) := by
  unfold revenue
  rw [eval_sub,P.task_eval,P.rebate_eval,P.answer_bill]
  ring

end Mott.Scene.Trial
