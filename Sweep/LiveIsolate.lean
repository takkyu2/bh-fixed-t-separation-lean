module

public import Sweep.LiveRestrict

/-! # Additivity of the trace and energy over disjoint invariant parts -/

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

theorem trace_add (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hi : Isolated D B C c) (q : α → ℝ) :
    kernelTrace D S B q = kernelTrace D S (B \ C) q + kernelTrace D S C q := by
  unfold kernelTrace
  rw [← sum_sdiff hi.1 (f := fun z => q z * biasIn D S B (source z) z)]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun z hz => by rw [bias_restrict D S hs hb hc hr (isolated_rest D hc hi) _ hz])
    (sum_congr rfl fun z hz => by rw [bias_restrict D S hs hb hc hr hi _ hz])

theorem energy_add (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hi : Isolated D B C c) (q : α → ℝ) :
    kernelEnergy D S B q = kernelEnergy D S (B \ C) q + kernelEnergy D S C q := by
  unfold kernelEnergy
  rw [← sum_sdiff hi.1 (f := fun z => 2 * q z * biasIn D S B q z + q z ^ 2)]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun z hz => by rw [bias_restrict D S hs hb hc hr (isolated_rest D hc hi) _ hz])
    (sum_congr rfl fun z hz => by rw [bias_restrict D S hs hb hc hr hi _ hz])

def ExactPart (C : Finset α) (q p : α → ℝ) :=
  ∀ a x, x ∈ C → D.run a x ∈ C → q x = p (D.run a x) - p x

variable {p : α → ℝ}

omit [Fintype ι] in
theorem exact_zero (he : ExactPart D C q p) (hc : mesh (D.run c) P = B) (h : B ⊆ C) :
    flow q B = 0 := by
  unfold flow
  rw [sum_congr rfl fun x hx => he c x (h hx) (h ((closed hc x).mpr hx)),
    sum_sub_distrib,rotate hc,sub_self]

omit [Fintype ι] in
theorem exact_lost (he : ExactPart D C q p) (c : Toss ι) (P : Finset α) :
    lost (D.run c) C P q = 0 := by
  unfold lost
  split
  · rename_i hh
    obtain ⟨_,x,hx⟩ := hh
    have hn : ∀ z, D.run c z ∈ C \ mesh (D.run c) P ↔ z ∈ C \ mesh (D.run c) P := by
      intro z
      rw [Finset.mem_sdiff,Finset.mem_sdiff,closed hx,closed (P := P) (f := D.run c) rfl]
    exact exact_zero D he (mesh_invariant hn) sdiff_subset
  rfl

end Mott.Wind.Resolvent
