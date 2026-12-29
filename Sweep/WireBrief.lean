module

public import Sweep.WireTime
public import Sweep.WireColor

/-! # Pulling the short-loop criterion back to the unfolded time clock -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq ι] {p : ℕ}
  {D : Switches ι α} {E : Switches ι β} {Z : Fin p ↪ α} {W : Fin p ↪ β}
  {σ : Toss ι → Wiring p} {u : Toss ι → α → Fin p} {v : Toss ι → β → Fin p}
  {x y : α} {z w : β} {a b : Fin p} {i : ι} {c d : Toss ι}
  {B C P : Finset α} {A T : Finset β}

theorem Isolated.all_settings (ht : Isolated D B C c) (hb : D.Built)
    (hc : mesh (D.run c) P = B) : sealedPart D B C := by
  refine sealed_of_step D hb ht.1 ?_
  intro w x hx hy
  rcases step_choice D hb hc w hx hy with h|h
  · rw [h,ht.2.1]
  rw [h]
  rcases split_at D B x with hs|⟨i,hl,hr,hx⟩
  · rw [complement_single D hb c hs,ht.2.1]
  obtain ⟨h₁,h₂⟩ := complement_pair D hb c hl hr
  rcases hx with rfl|rfl
  · rw [h₁,ht.2.1,ht.2.2 i hl hr]
  rw [h₂,ht.2.1,ht.2.2 i hl hr]

open Atlas.Stack
variable {n m q N M F : ℕ} {G : Switches ι (Port q N M)} {I : Fin p ↪ Port q N M}
  {r : Toss ι → Port q N M → Fin p}

def briefAt (D : Switches ι α) (B : Finset α) (c : Toss ι) (F : ℕ) :=
  ∀ x ∉ B, #(loop (D.run c) x) ≤ F

theorem SectionMap.unfold_brief (h : SectionMap D Z σ u) (g : SectionMap G I σ r)
    (hI : ∀ c z, ∃ l < week m N M, (G.run c ^ l) (I (r c z)) = z)
    (hc : mesh (D.run c) P = B) (hb : briefAt D B c F) :
    Brief (G.run c) (relay Z r c B) (week m N M * F) := by
  intro z hz
  let U := loop (D.run c) (Z (r c z))
  let f := fun t : ℕ × α => (G.run c ^ t.1) (I (u c t.2))
  have ht : visits (G.run c) z ⊆ ((range (week m N M)) ×ˢ U).image f := by
    intro w hw
    have hs : Z (r c w) ∈ U := by
      unfold U
      rw [mem_loop,h.strand,h.origin,h.origin]
      exact ((g.strand c w z).mp (mem_filter.mp hw).2.2).symm
    obtain ⟨l,hl,he⟩ := hI c w
    refine mem_image.mpr ⟨(l,Z (r c w)),mem_product.mpr ⟨mem_range.mpr hl,hs⟩,?_⟩
    simpa only [f,h.origin] using he
  refine (card_le_card ht).trans (card_image_le.trans ?_)
  rw [card_product,card_range]
  exact Nat.mul_le_mul_left _ (hb _ (fun hh => hz ((h.live g hc _).mpr hh)))

end Mott.Wind.Resolvent
