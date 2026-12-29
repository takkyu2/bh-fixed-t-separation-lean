module

public import Sweep.MarkHigh

/-! # Moving the retained current between the whole set and its principal part -/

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

variable {s : α → Site L} {q₃ : Axis → α → ℝ} {J t : ℕ}

open Sweep.Current Sweep.Bose

variable [NeZero L] {R : ℝ} {m : ℕ}

open Spray

variable (S : Spray α)

omit [Fintype α] [NeZero L] in
theorem full_partial (s : α → Site L) (q₃ : Axis → α → ℝ) (B : Finset α) :
    partialMass 0 s q₃ B = chargeMass s q₃ B := by
  have he : low L 0 = univ := by ext; simp [low]
  simp only [partialMass,tested,scan,modeR_sq,chargeMass,vectorCost,currents,normCost,datum,
    Sweep.Current.neg,div_eq_inv_mul,he]

omit [Fintype α] in
theorem charge_swap (s : α → Site L) (q₃ : Axis → α → ℝ) (h : C ⊆ B) :
    chargeMass s q₃ C ≤ 2 * chargeMass s q₃ B + 2 * chargeMass s q₃ (B \ C) := by
  simp only [← full_partial,partialMass,tested,← scan_mul,← scan_add]
  refine scan_mono fun i k e => ?_
  unfold flow
  rw [sum_sdiff_eq_sub h]
  linarith only [sq_nonneg ((∑ z ∈ C, modeR s (q₃ i) k e z) - 2 * ∑ z ∈ B, modeR s (q₃ i) k e z)]

omit [Fintype α] in
theorem charge_pos (s : α → Site L) (q₃ : Axis → α → ℝ) (B : Finset α) :
    0 ≤ chargeMass s q₃ B := vector_nonneg _ _

omit [Fintype α] [NeZero L] in
theorem charge_empty (s : α → Site L) (q₃ : Axis → α → ℝ) :
    chargeMass s q₃ ∅ = 0 := by
  simp [← full_partial,partialMass,tested,scan,flow]

end Mott.Wind.Resolvent
