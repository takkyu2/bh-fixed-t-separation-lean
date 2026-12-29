module

public import Sweep.Model

/-! # Simultaneous cancellation and length tests on a single history -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

/-- The two signs occur on the same history. Every winding cycle must
contain at least L/d particles per turn. No conditioning of the law. -/
def balanced (d : ℝ) (i : Axis) (h : History L n) : Prop :=
  W h.2.2 i = 0 ∧
  (∀ A ∈ cycles h.1, (L:ℝ)*|(WC h.2.2 i A:ℝ)| ≤ d * A.card) ∧
  (∃ A ∈ cycles h.1, 0 < WC h.2.2 i A) ∧ (∃ A ∈ cycles h.1, WC h.2.2 i A < 0)

def balanceProb (v g d : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h * (if balanced d i h then (1:ℝ) else 0)

def retained (v g d : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h * (if balanced d i h then
    ∑ A ∈ cycles h.1, (WC h.2.2 i A:ℝ)^2 else 0)

def shortI (v g d : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h *
    ∑ A ∈ cycles h.1, if d * A.card < (L:ℝ) then (WC h.2.2 i A:ℝ)^2 else 0

end Sweep
