module

public import Sweep.LiveFallback

/-! # Geometric costs determined entirely by the finite circuit -/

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

def smallCost (B : Finset α) (Q : ℕ) := #B * (4 + 10 * (Q:ℝ)^2)

def Small (B : Finset α) (q : α → ℝ) (Q : ℕ) :=
  ∃ φ : α → ℝ, ExactPart D B q φ ∧ ∀ z ∈ B, |φ z| ≤ Q

def costs (r : ℝ) (L : ℕ) (c : Toss ι) (B : Finset α) (q : α → ℝ) : Set ℝ :=
  {u | u = worst r B ∨
    (∃ Q, Small D B q Q ∧ u = smallCost B Q) ∨
    ∃ C : Finset α, ∃ Q : ℕ, ∃ s : C → Sweep.Site L, ∃ b : Sweep.Site L → C,
      1 ≤ r * #C ∧ Isolated D B C c ∧ Small D (B \ C) q Q ∧ Sweep.Chain.Chart (live D C c) s b Q ∧
      u = smallCost (B \ C) Q + chargeCost s (2*Q^3) q}

def geometry (r : ℝ) (L : ℕ) (c : Toss ι) (B : Finset α) (q : α → ℝ) :=
  sInf (costs D r L c B q)

omit [Fintype α] [Fintype ι] in
theorem geometry_le [NeZero L] (hp : 0 < r) {u : ℝ}
    (hc : u ∈ costs D r L c B q) :
    geometry D r L c B q ≤ u := by
  refine csInf_le ⟨0,?_⟩ hc
  rintro x (rfl|⟨Q,_,rfl⟩|⟨C,Q,s,b,_,_,_,_,rfl⟩)
  · unfold worst; positivity
  · unfold smallCost; positivity
  have hh := budget_pos s (fun z => (q z:ℂ))
  change 0 ≤ smallCost (B \ C) Q + chargeCost s (2*Q^3) q
  unfold smallCost chargeCost traceBill traceCost
  simp only [datum]
  positivity

theorem small_estimate (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (ht : Small D B q Q) (hq : ∀ z, |q z| ≤ 1) :
    residualCost D S q B ≤ smallCost B Q := by
  obtain ⟨φ,hg,hu⟩ := ht
  rw [residualCost,exact_zero D hg hc (Subset.refl _),mul_zero,zero_mul,add_zero,
    zero_pow (by decide : 2 ≠ 0),sub_zero]
  exact gauge_bound D S hs hb hc hg hu hq

end Mott.Wind.Resolvent
