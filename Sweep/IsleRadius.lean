module

public import Sweep.IsleClass

/-! # All intermediate distance levels occur in a retained component -/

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

omit [Fintype ι] in
theorem isle_radius (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hf : Embedded D s q₃) (hx : x ∈ B) (hz : z ∈ isle D B x) :
    separation (s x) (s z) ≤ #(isle D B x) := by
  let d := fun y => separation (s x) (s y)
  have hd : d x = 0 := sep_self _
  have he : range (d z) ⊆ (isle D B x).image d := by
    intro n hn
    have h := mem_range.mp hn
    by_contra hn'
    have hu (y) (hy : y ∈ isle D B x) : d y ≠ n := fun e =>
      hn' (mem_image.mpr ⟨y,hy,e⟩)
    let A := (isle D B x).filter fun y => d y ≤ n
    have ha : sealedPart D B A := by
      refine sealed_of_step D hb ((filter_subset _ _).trans (filter_subset _ _)) ?_
      intro w y hy hv
      have hw := isle_walk D hb hc w hy hv x
      simp only [A,mem_filter,hw]
      refine and_congr_right fun hy' => ?_
      have h₁ : d (D.run w y) ≤ d y + 1 :=
        (sep_triangle _ (s y) _).trans (Nat.add_le_add_left (hf.1 w y) _)
      have h₂ : d y ≤ d (D.run w y) + 1 :=
        (sep_triangle _ (s (D.run w y)) _).trans
          (Nat.add_le_add_left ((sep_symm _ _).trans_le (hf.1 w y)) _)
      have hh := hu _ hy'
      have hj := hu _ (hw.mpr hy')
      omega
    have hx' : x ∈ A := mem_filter.mpr ⟨at_isle D hx,by simp [hd]⟩
    exact (not_le_of_gt h) (mem_filter.mp (((mem_filter.mp hz).2 A ha).mpr hx')).2
  exact (card_range _).symm.trans_le ((card_le_card he).trans card_image_le)

def origin (x : α) (C : Finset α) : α :=
  if h : C.Nonempty then h.choose else x

omit [Fintype α] in
theorem origin_same (x y : α) (h : C.Nonempty) :
    origin x C = origin y C := by simp [origin,h]

omit [Fintype α] in
theorem origin_mem (x : α) (h : C.Nonempty) : origin x C ∈ C := by
  rw [origin,dite_eq_left h]
  exact h.choose_spec

def port (B : Finset α) (x : α) := origin x (isle D B x)

omit [Fintype ι] in
theorem port_close (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hf : Embedded D s q₃) (hx : x ∈ B \ corePart D Q B) :
    separation (s (port D B x)) (s x) ≤ Q := by
  have hu := (mem_sdiff.mp hx).1
  rw [sep_symm]
  exact (isle_radius D hb hc hf hu (origin_mem x ⟨x,at_isle D hu⟩)).trans (isle_card D hx)

omit [Fintype ι] in
theorem port_step (hb : D.Built) (hc : mesh (D.run c) P = B)
    (w : Toss ι) (hx : x ∈ B) (hy : D.run w x ∈ B) :
    port D B (D.run w x) = port D B x := by
  rw [port,port,isle_step D hb hc w hx hy]
  exact origin_same _ _ ⟨x,at_isle D hx⟩

end Mott.Wind.Resolvent
