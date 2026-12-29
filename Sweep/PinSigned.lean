module

public import Sweep.PinUnconditional

/-! # Signed cancellation between residual trace, marked arcs and neighboring unmarked cycles -/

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


def flow (q : α → ℝ) (A : Finset α) := ∑ z ∈ A, q z

def arcPower (f : Perm α) (P : Finset α) (q : α → ℝ) := ∑ z ∈ P, arc f P q z ^ 2

def touchingFlow (P : Finset α) (c : Toss ι) (w : Finset α → ℝ) (q : α → ℝ) :=
  ∑ C ∈ fringe D P c, w (mesh (D.run c) P ∪ C) * flow q C

def deviation (P : Finset α) (c : Toss ι) (w : Finset α → ℝ) (q : α → ℝ) :=
  let B := mesh (D.run c) P
  touchingFlow D P c w q - w B * trace D B P q

theorem touch_add (h : C ∈ fringe D P c) (q : α → ℝ) :
    flow q (mesh (D.run c) P ∪ C) = flow q (mesh (D.run c) P) + flow q C :=
  sum_union (dark_off (mem_filter.mp h).1)

theorem signed_balance (hb : D.Built) (P : Finset α) (w : Finset α → ℝ) (q : α → ℝ) :
    ((fair ι).law.eval fun c =>
      let B := mesh (D.run c) P
      w B * arcPower (D.run c) P q) =
    ((fair ι).law.eval fun c =>
      let B := mesh (D.run c) P
      w B * energy D B P q + 2 * (flow q B * deviation D P c w q)) := by
  have h₁ := full_first D hb P (fun B => flow q B * w B) (fun _ => q)
  have h₂ := full_second D hb P w (fun _ => q)
  have hh (a : Toss ι) :
      ∑ C ∈ fringe D P a, flow q (mesh (D.run a) P ∪ C) * w (mesh (D.run a) P ∪ C) * flow q C =
      flow q (mesh (D.run a) P) * touchingFlow D P a w q +
      ∑ C ∈ fringe D P a, w (mesh (D.run a) P ∪ C) * (flow q C)^2 := by
    rw [touchingFlow,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun C hC => by rw [touch_add D hC]; ring
  change _ = (fair ι).law.eval (fun a => ∑ C ∈ fringe D P a,
    flow q (mesh (D.run a) P ∪ C) * w (mesh (D.run a) P ∪ C) * flow q C) at h₁
  simp only [hh,Weighted.eval_add] at h₁
  unfold deviation arcPower
  simp only [mul_sub,← mul_assoc (flow q _) (w _),Weighted.eval_add,Weighted.eval_mul,
    Weighted.eval_sub,h₂,h₁]
  simp only [flow]
  ring

end Mott.Wind.Resolvent
