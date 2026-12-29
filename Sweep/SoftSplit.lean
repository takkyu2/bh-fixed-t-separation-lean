module

public import Sweep.SoftCenter
public import Sweep.SoftDual

/-! # A signed current estimate with the translational mode removed exactly -/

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

def principal (r : ℝ) (B : Finset α) := (2-r)/(2 * flow S.p B)

def traceError (r : ℝ) (b : Finset α → ℝ) (q : α → ℝ) :=
  remainder D S (fun B => principal S r B + b B) q

theorem splitting (hs : Covers D S) (hb : D.Built)
    {r : ℝ} (hr : ∀ z, S.p z = 0 ∨ S.p z = r) (b : Finset α → ℝ) (q : α → ℝ) :
    ((blend ι S).eval fun a =>
      let B := kept D a
      let M := flow q B
      arcPower (D.run a.1) (marks a.2) q + (1+2*b B) * M^2 +
        (traceError D S r b q B - M)^2) =
    ((blend ι S).eval fun a =>
      let B := kept D a
      kernelEnergy D S B (centered S q B) + (traceError D S r b q B)^2) := by
  let Y := blend ι S
  apply add_right_cancel (b := Y.eval (fun a =>
    (2-r) * average S q (kept D a) * flow q (kept D a)))
  have h := current_square D S hs (fun B => principal S r B + b B) q
  rw [← Y.eval_add,← Y.eval_add]
  refine Eq.trans (Y.eval_congr ?_) (h.trans (Y.eval_congr ?_))
  · intro a _
    unfold traceError principal average
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  intro a _
  have hc : mesh (D.run a.1) (marks a.2) = kept D a := rfl
  dsimp only [traceError]
  rw [centered_energy D S hs hb hc hr,add_right_comm]

theorem split_bound (hs : Covers D S) (hb : D.Built)
    {r : ℝ} (hr : ∀ z, S.p z = 0 ∨ S.p z = r) (b : Finset α → ℝ) (q : α → ℝ)
    (hn : ∀ B, 0 ≤ b B) :
    ((blend ι S).eval fun a =>
      arcPower (D.run a.1) (marks a.2) q + flow q (kept D a)^2) ≤
    ((blend ι S).eval fun a =>
      let B := kept D a
      kernelEnergy D S B (centered S q B) + (traceError D S r b q B)^2) := by
  rw [← splitting D S hs hb hr]
  refine Weighted.eval_mono _ fun a _ => ?_
  exact (add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _)
    (le_add_of_nonneg_right (mul_nonneg zero_le_two (hn _))))).trans
      (le_add_of_nonneg_right (sq_nonneg _))

end Mott.Wind.Resolvent
