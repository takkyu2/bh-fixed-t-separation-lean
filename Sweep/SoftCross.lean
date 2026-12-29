module

public import Sweep.SoftPacket

/-! # Exact signed off-diagonal correction for rebuilding cycles -/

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

def offDiagonal (f : Perm α) (P : Finset α) (q : α → ℝ) :=
  ∑ x ∈ P, ∑ y ∈ P.erase x,
    (2 * flag (y ∈ loop f x) - 1) * arc f P q x * arc f P q y

theorem on_off (f : Perm α) (P : Finset α) (q : α → ℝ) :
    2 * self q f = arcPower f P q + 2 * removedPower f P q +
      flow q (mesh f P)^2 + offDiagonal f P q := by
  let d := arc f P q
  let h := fun x y => (2 * flag (y ∈ loop f x) - 1) * d x * d y
  have hd (x : α) (hx : x ∈ P) :
      (∑ y ∈ P, h x y) = d x ^ 2 + ∑ y ∈ P.erase x, h x y := by
    rw [← add_sum_erase P (h x) hx]
    have : h x x = d x ^ 2 := by dsimp only [h]; rw [flag_one (own _ _)]; ring
    rw [this]
  have ha : (∑ x ∈ P, ∑ y ∈ P, h x y) = arcPower f P q + offDiagonal f P q := by
    rw [sum_congr rfl hd,sum_add_distrib]; rfl
  have ht : 2 * (∑ x ∈ P, ∑ y ∈ P, d x * (d y * flag (y ∈ loop f x))) =
      (∑ x ∈ P, d x)^2 + ∑ x ∈ P, ∑ y ∈ P, h x y := by
    rw [sq,sum_mul,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun y _ => by unfold h; ring
  rw [ha,sum_arcs f P q] at ht
  rw [all_packets, mul_add,ht]
  ring

def covariance (q : α → ℝ) :=
  (blend ι S).eval fun a => offDiagonal (D.run a.1) (marks a.2) q

def currentSquare (q : α → ℝ) :=
  (blend ι S).eval fun a => flow q (kept D a)^2

theorem exact_renewal (hs : Covers D S) (q : α → ℝ) :
    2 * (fair ι).law.eval (fun c => self q (D.run c)) =
    renewal D S q + currentSquare D S q + covariance D S q := by
  have hh : (fair ι).law.eval (fun c => self q (D.run c)) =
      (blend ι S).eval (fun a => self q (D.run a.1)) := by
    simp only [blend,Weighted.paired_eval,Weighted.eval_const,total,mul_one]
  rw [hh,renewal_eq D S hs q,← Weighted.eval_mul,currentSquare,covariance,
    ← Weighted.eval_add,← Weighted.eval_add]
  exact Weighted.eval_congr _ fun _ _ => on_off _ _ _

end Mott.Wind.Resolvent
