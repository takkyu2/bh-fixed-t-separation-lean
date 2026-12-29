module

public import Sweep.LiveGauge

/-! # Removing drift terms pointwise without choosing a component measurably in the exposure -/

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

open Spray

variable (S : Spray α)

def residualCost (q : α → ℝ) (B : Finset α) :=
  kernelEnergy D S B q + 2 * flow q B * (flow q univ - kernelTrace D S B q) - flow q B ^ 2

theorem identity_cost (hs : Covers D S) (q : α → ℝ) :
    ((blend ι S).eval fun a =>
      arcPower (D.run a.1) (marks a.2) q + flow q (kept D a)^2) =
    ((blend ι S).eval fun a => residualCost D S q (kept D a)) := by
  let t := fun B => flow q univ - kernelTrace D S B q
  apply add_right_cancel (b := (blend ι S).eval fun a =>
    (t (kept D a) - flow q (kept D a))^2)
  rw [← Weighted.eval_add,← Weighted.eval_add]
  refine Eq.trans (Weighted.eval_congr _ ?_) ((current_square D S hs (fun _ => 0) q).trans
    (Weighted.eval_congr _ ?_))
  · intro a _
    simp [t,remainder]
  intro a _
  unfold residualCost remainder t
  ring

theorem residual_compare (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (q : α → ℝ) :
    residualCost D S q B ≤ kernelEnergy D S B (centered S q B) +
      2 * flow q univ ^ 2 + 2 * (kernelTrace D S B q - principal S r B * flow q B)^2 := by
  have ht : (2-r) * average S q B * flow q B = 2 * principal S r B * flow q B^2 := by
    simp only [principal,average,div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  unfold residualCost
  rw [centered_energy D S hs hb hc (fun x => Or.inr (hr x)),ht]
  linarith only [sq_nonneg (flow q B -
    (flow q univ - (kernelTrace D S B q - principal S r B * flow q B))),
    sq_nonneg (flow q univ + (kernelTrace D S B q - principal S r B * flow q B))]

theorem residual_isolate (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hi : Isolated D B C c) {p : α → ℝ}
    (he : ExactPart D (B \ C) q p) :
    residualCost D S q B = kernelEnergy D S (B \ C) q + residualCost D S q C := by
  have hm := mesh_invariant (isolated_rest D hc hi).2.1
  have hf : flow q B = flow q C := by
    have hz := exact_zero D he hm (Subset.refl _)
    unfold flow at hz ⊢
    rw [← sum_sdiff hi.1,hz,zero_add]
  unfold residualCost
  rw [trace_add D S hs hb hc hr hi,energy_add D S hs hb hc hr hi,
    gauge_trace D S hs hm he,hf]
  ring

end Mott.Wind.Resolvent
