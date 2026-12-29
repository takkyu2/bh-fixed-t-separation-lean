module

public import Sweep.IsleStep

/-! # The smallest closed component containing one retained wire -/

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

def isle (B : Finset α) (x : α) :=
  B.filter fun y => ∀ C, sealedPart D B C → (y ∈ C ↔ x ∈ C)

omit [Fintype ι] in
theorem at_isle (hx : x ∈ B) : x ∈ isle D B x := mem_filter.mpr ⟨hx,fun _ _ => .rfl⟩

omit [Fintype ι] in
theorem isle_card (hx : x ∈ B \ corePart D Q B) : #(isle D B x) ≤ Q := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  by_contra! hh
  refine hn (mem_filter.mpr ⟨hx,fun C hc hy => hh.trans_le (card_le_card ?_)⟩)
  exact fun z hz => ((mem_filter.mp hz).2 C hc).mpr hy

omit [Fintype ι] in
theorem isle_eq (hy : y ∈ isle D B x) : isle D B y = isle D B x := by
  ext z
  simp only [isle,mem_filter]
  exact and_congr_right' (forall_congr' fun C => forall_congr' fun hc => by
    rw [(mem_filter.mp hy).2 C hc])

omit [Fintype ι] in
theorem isle_step (hb : D.Built) (hc : mesh (D.run c) P = B)
    (w : Toss ι) (hx : x ∈ B) (hy : D.run w x ∈ B) :
    isle D B (D.run w x) = isle D B x := by
  exact isle_eq D (mem_filter.mpr ⟨hy,fun C hs => sealed_step D hb hc hs w hx hy⟩)

omit [Fintype ι] in
theorem isle_walk (hb : D.Built) (hc : mesh (D.run c) P = B)
    (w : Toss ι) (hx : x ∈ B) (hy : D.run w x ∈ B) (z : α) :
    D.run w x ∈ isle D B z ↔ x ∈ isle D B z := by
  simp only [isle,mem_filter,hx,hy,true_and]
  exact forall_congr' fun C => forall_congr' fun hs => by rw [sealed_step D hb hc hs w hx hy]

omit [Fintype ι] in
theorem isle_sealed (hb : D.Built) (hc : mesh (D.run c) P = B) (z : α) :
    sealedPart D B (isle D B z) :=
  sealed_of_step D hb (filter_subset _ _) fun w _ hx hy => isle_walk D hb hc w hx hy z

end Mott.Wind.Resolvent
