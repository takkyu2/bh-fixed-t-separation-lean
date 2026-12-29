module

public import Sweep.DrainGate

/-! # A collection of short closed original orbits carries only bounded primitives -/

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


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}


def noGates (f : Perm α) : Switches Empty α where
  run _ := f
  left := Empty.elim
  right := Empty.elim
  toggle i := Empty.elim i

omit [Fintype α] in
theorem noGates_built (f : Perm α) : (noGates f).Built :=
  ⟨fun i => Empty.elim i,fun i => Empty.elim i,fun i => Empty.elim i,
    fun i => Empty.elim i,fun _ _ _ _ _ => rfl⟩

theorem noGates_core (hc : mesh f B = B) (h : ∀ x ∈ B, #(loop f x) ≤ m) :
    corePart (noGates f) m B = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  have he : sealedPart (noGates f) B (loop f x) := by
    intro c _
    refine ⟨fun z hz => ?_,loop_closed (listed f x),fun i => Empty.elim i⟩
    exact follow hx (mem_loop.mp hz) fun y => (closed hc y).mpr
  exact (h x hx).not_gt (ht _ he (own _ _))

omit [Fintype ι] in
theorem short_closed (hf : Embedded D s q₃) (hl : 8*m+3 ≤ L)
    (hc : mesh (D.run c) B = B) (h : ∀ x ∈ B, #(loop (D.run c) x) ≤ m)
    (i : Axis) :
    flow (q₃ i) B = 0 ∧ primitiveOn (D.run c) B (q₃ i) m := by
  let H := noGates (D.run c)
  have he : Embedded H s q₃ :=
    ⟨fun _ => hf.1 c,fun j _ => hf.2 j c⟩
  have hp := primitive_outside H (noGates_built _) (c := fun i => Empty.elim i)
    (P := B) (B := B) hc he hl i
  rw [show corePart H m B = ∅ from noGates_core hc h,sdiff_empty] at hp
  refine ⟨?_,hp⟩
  change primitiveOn (D.run c) B _ _ at hp
  obtain ⟨p,hp,_⟩ := hp
  rw [flow,sum_congr rfl hp,sum_sub_distrib,rotate hc,sub_self]

omit [Fintype ι] in
theorem short_mass (hf : Embedded D s q₃) (hl : 8*m+3 ≤ L) (hs : Crowded s Q) (hQ : 1 ≤ Q)
    (hc : mesh (D.run c) B = B) (h : ∀ x ∈ B, #(loop (D.run c) x) ≤ m)
    (j : Axis) (hδ : 0 ≤ δ) (R : ℝ) :
    (quartModes s q₃ R j hδ).mass B ≤ 6144000 * Q * (m:ℝ)^2 * #B := by
  have hh := short_closed D hf hl hc h
  rw [quart_mass,(hh j).1]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add]
  exact (partial_le _ _ _ _).trans (primitive_vector hc (fun i => (hh i).2) (hf.1 c) hs hQ)

end Mott.Wind.Resolvent
