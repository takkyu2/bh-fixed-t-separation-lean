module

public import Sweep.IslePotential

/-! # A simultaneous primitive along the omitted restored cycles -/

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

omit [Fintype ι] in
theorem primitive_skipped (hb : D.Built) (hf : Embedded D s q₃)
    (hl : 8*Q + 3 ≤ L) (i : Axis) (c : Toss ι) (P : Finset α) :
    primitiveOn (D.run c) (skipped D Q c P) (q₃ i) Q := by
  let B := fun x => mesh (D.run c) P ∪ loop (D.run c) x
  have hx (z : α) (hz : z ∈ skipped D Q c P) : z ∈ B z \ corePart D Q (B z) :=
    mem_sdiff.mpr ⟨mem_union_right _ (own _ _),(mem_filter.mp hz).2⟩
  refine ⟨fun z => localHeight D s (B z) i z,fun z hz => ?_,
    fun z hz => small_height D hb (add_one _ _ _) hf (hx z hz) i⟩
  have hh : (D.run c).SameCycle z (D.run c z) :=
    mem_loop.mp ((loop_closed (listed _ z) z).mpr (own _ _))
  have he : B (D.run c z) = B z := by dsimp only [B]; rw [← loop_eq hh]
  dsimp only
  rw [he]
  have hi := isolated_rest D (add_one (D.run c) P z) (core_isolated D (add_one _ _ _) Q)
  exact small_exact D hb (add_one _ _ _) hf hl i c z (hx z hz) ((hi.2.1 z).mpr (hx z hz))

theorem primitive_zero (hc : ∀ x, f x ∈ B ↔ x ∈ B) (h : primitiveOn f B q Q) :
    flow q B = 0 := by
  obtain ⟨p,hp,_⟩ := h
  unfold flow
  rw [sum_congr rfl hp,sum_sub_distrib,rotate (mesh_invariant hc),sub_self]

end Mott.Wind.Resolvent
