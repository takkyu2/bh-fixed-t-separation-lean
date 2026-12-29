module

public import Sweep.ShardAll
public import Sweep.ProbeEmpty

/-! # An exact two-stage sampling rule for independent marks -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


variable {U T V A : Finset α} {h j k m : ℕ} {i : α}


open Spray
variable (S H R : Spray α) {r : ℝ}


def draw (S : Spray α) (U : Finset α) (w : Finset α → ℝ) :=
  S.law.eval fun y => w (U ∩ marks y)

theorem draw_step (hx : x ∉ U) (w : Finset α → ℝ) :
    draw S (insert x U) w =
      S.p x * draw S U (fun V => w (insert x V)) + (1-S.p x) * draw S U w := by
  unfold draw
  rw [← Weighted.eval_mul,← Weighted.eval_mul,← Weighted.eval_add,← S.resample x]
  refine S.law.eval_congr fun y _ => ?_
  have ht : insert x U ∩ marks (setBit x true y) = insert x (U ∩ marks y) := by
    ext z
    by_cases h : z = x <;> simp [h,setBit]
  have hf : insert x U ∩ marks (setBit x false y) = U ∩ marks y := by
    ext z
    by_cases h : z = x <;> simp [h,hx,setBit]
  simp only [both,ht,hf]

theorem draw_two (hr : ∀ x, S.p x = H.p x * R.p x) (U : Finset α) (w : Finset α → ℝ) :
    draw S U w = draw H U (fun V => draw R V w) := by
  induction U using Finset.induction_on generalizing w with
  | empty => simp [draw,Weighted.eval_const]
  | @insert x U hx ih =>
    rw [draw_step _ hx,draw_step H hx,hr,ih,ih]
    have hh :
        draw H U (fun V => draw R (insert x V) w) =
        R.p x * draw H U (fun V => draw R V (fun A => w (insert x A))) +
          (1-R.p x) * draw H U (fun V => draw R V w) := by
      unfold draw
      rw [← Weighted.eval_mul,← Weighted.eval_mul,← Weighted.eval_add]
      exact H.law.eval_congr fun y _ => draw_step R (fun h => hx (mem_inter.mp h).1) w
    rw [hh]
    ring

theorem draw_full (w : Finset α → ℝ) :
    draw S univ w = S.law.eval (fun y => w (marks y)) := by simp [draw]

end Mott.Wind.Resolvent
