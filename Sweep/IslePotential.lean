module

public import Sweep.IsleRadius

/-! # A bounded height compatible with all possible internal switches -/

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

open Spray

variable (S : Spray α)

def localHeight [NeZero L] (s : α → Site L) (B : Finset α) (i : Axis) (x : α) :=
  let y := port D B x
  Sweep.Chain.height s i y x - Sweep.Chain.height s i y y

variable [NeZero L]

omit [Fintype ι] in
theorem small_height (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hf : Embedded D s q₃) (hx : x ∈ B \ corePart D Q B) (i : Axis) :
    |localHeight D s B i x| ≤ Q :=
  (height_dist s i (port D B x) (port D B x) x).trans
    (Nat.cast_le.mpr (port_close D hb hc hf hx))

omit [Fintype ι] in
theorem small_exact (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hf : Embedded D s q₃) (hl : 8*Q + 3 ≤ L) (i : Axis) :
    ExactPart D (B \ corePart D Q B) (q₃ i) (localHeight D s B i) := by
  intro w x hx hy
  have ha := port_close D hb hc hf hx
  have hh := port_close D hb hc hf hy
  have he := port_step D hb hc w (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  rw [he] at hh
  have ht : Sweep.Chain.Fits (location s i) L 1 x (D.run w x) (q₃ i x) := by
    obtain ⟨h,u,hu⟩ := hf.2 i w x
    exact ⟨by simpa using h,u,hu⟩
  have hv := height_eq (y := port D B x)
    ((Nat.mul_le_mul_left 8 ha).trans (by omega))
    ((Nat.mul_le_mul_left 8 hh).trans (by omega)) (by omega) (hf.1 w x) ht
  dsimp only [localHeight]
  rw [he,hv]
  ring

omit [Fintype ι] in
theorem outside_small (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hf : Embedded D s q₃) (hl : 8*Q + 3 ≤ L) (i : Axis) :
    Small D (B \ corePart D Q B) (q₃ i) Q :=
  ⟨_,small_exact D hb hc hf hl i,fun _ hx => small_height D hb hc hf hx i⟩

def primitiveOn (f : Perm α) (B : Finset α) (q : α → ℝ) (Q : ℕ) : Prop :=
  ∃ p : α → ℝ, (∀ x ∈ B, q x = p (f x) - p x) ∧ ∀ x ∈ B, |p x| ≤ Q

omit [Fintype ι] in
theorem primitive_outside (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hf : Embedded D s q₃) (hl : 8*Q + 3 ≤ L) (i : Axis) :
    primitiveOn (D.run c) (B \ corePart D Q B) (q₃ i) Q := by
  obtain ⟨p,he,ht⟩ := outside_small D hb hc hf hl i
  have hi := isolated_rest D hc (core_isolated D hc Q)
  exact ⟨p,fun x hx => he c x hx ((hi.2.1 x).mpr hx),ht⟩

end Mott.Wind.Resolvent
