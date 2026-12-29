module

public import Sweep.SoftMoments

/-! # Restoration of every missed cycle, including components with no contact -/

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

theorem expose (w value : Finset α → ℝ) (F : Finset α → Perm α → Finset α → ℝ)
    (he : ∀ B, portion D S B * value B =
      (blend ι S).eval (fun a => F B (D.run a.1) (marks a.2))) :
    ((blend ι S).eval fun a => w (kept D a) * value (kept D a)) =
      (blend ι S).eval fun a => ∑ B : Finset α, w B * F B (D.run a.1) (marks a.2) := by
  conv_lhs =>
    rw [Weighted.eval_congr _ (fun a _ =>
      (sum_here (D.run a.1) (marks a.2) (fun B => w B * value B)).symm)]
  rw [Weighted.eval_sum,Weighted.eval_sum]
  refine sum_congr rfl fun B _ => ?_
  rw [Weighted.eval_mul,Weighted.eval_mul,mul_assoc,← he B,mul_comm (value B)]
  rfl

theorem all_first (hs : Covers D S) (w : Finset α → ℝ) (q : Finset α → α → ℝ) :
    ((blend ι S).eval fun a =>
      let B := kept D a
      w B * kernelTrace D S B (q B)) =
      (blend ι S).eval fun a =>
        let f := D.run a.1
        let P := marks a.2
        ∑ C ∈ dark f P, w (mesh f P ∪ C) * (∑ z ∈ C, q (mesh f P ∪ C) z) := by
  refine (expose D S w (fun B => kernelTrace D S B (q B)) (fun B f P => lost f B P (q B))
    (fun B => integrated_trace D S hs B (q B))).trans ?_
  exact Weighted.eval_congr _ fun a _ => by
    simpa using sum_lost (D.run a.1) (marks a.2) w q 1 one_ne_zero

theorem all_second (hs : Covers D S) (w : Finset α → ℝ) (q : Finset α → α → ℝ) :
    ((blend ι S).eval fun a =>
      let B := kept D a
      w B * kernelEnergy D S B (q B)) =
      (blend ι S).eval fun a =>
        let f := D.run a.1
        let P := marks a.2
        let A := mesh f P
        w A * arcPower f P (q A) +
          2 * ∑ C ∈ dark f P, w (A ∪ C) * (∑ z ∈ C, q (A ∪ C) z) ^ 2 := by
  refine (expose D S w (fun B => kernelEnergy D S B (q B))
    (fun B f P => flag (mesh f P = B) * arcPower f P (q B) + 2 * lost f B P (q B) ^ 2)
    (fun B => integrated_energy D S hs B (q B))).trans ?_
  refine Weighted.eval_congr _ fun a _ => ?_
  let f := D.run a.1
  let P := marks a.2
  let R := fun B => arcPower f P (q B)
  have hw (B : Finset α) : w B * (flag (mesh f P = B) * R B + 2 * lost f B P (q B) ^ 2) =
      (w B * R B) * flag (mesh f P = B) + 2 * (w B * lost f B P (q B) ^ 2) := by ring
  rw [sum_congr rfl (fun B _ => hw B),sum_add_distrib,sum_here f P (fun B => w B * R B),
    ← mul_sum,sum_lost f P w q 2 (by decide)]

end Mott.Wind.Resolvent
