module

public import Sweep.BalanceModel

/-! # Macroscopic winding observables at fixed density -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

/-- Length and winding are tested on the very same exchange cycle. -/
def selected (ρ q : ℝ) (i : Axis) (h : History L n) (A : Finset (Label L)) :=
  ρ * ((L^3:ℕ):ℝ) ≤ A.card ∧ q ≤ (WC h.2.2 i A:ℝ)^2

def macroPart (ρ q : ℝ) (i : Axis) (h : History L n) :=
  ∑ A ∈ cycles h.1, if selected ρ q i h A then (WC h.2.2 i A:ℝ)^2 else 0

def macroI (v g ρ : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h * macroPart ρ 0 i h

def macroKept (v g d ρ q : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h *
    (if balanced d i h then macroPart ρ q i h else 0)

def macroProb (v g d ρ q : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h *
    (if balanced d i h ∧ ∃ A ∈ cycles h.1, selected ρ q i h A then (1:ℝ) else 0)

end Sweep

