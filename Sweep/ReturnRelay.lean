module

public import Sweep.ReturnSwap

/-! # Relaying retained rows and controlling omitted orbits after one arc closes -/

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

open Sweep.Chain

variable {L Q J R r M : ℕ} {s : α → Site L} {q₃ : Axis → α → ℝ} {o : Site L}
  {f : α → ℝ} {U : Finset C}
variable {t : β → Site L} {δ k : ℕ}

variable {K : ℕ} {D' : Switches ι α} {P' : Finset α}


def Returns (g : Perm α) (Z : Fin p ↪ α) (π : Wiring p) :=
  ∀ j, g.SameCycle (Z j) (Z (π j))

theorem SectionMap.returns (h : SectionMap D Z σ u) (c : Toss ι) (x y : α) :
    Returns ((redirect D (swap x y)).run c) Z
      (crossed σ (outlet D σ u c x) (outlet D σ u c y) c) := by
  intro j
  rw [← h.routed]
  exact next_same _ _ _

theorem Returns.mesh_eq (ht : Returns (D.run c) Z (σ c)) (hc : mesh (D.run c) P = B)
    (g : SectionMap E W σ v) :
    mesh (E.run c) (relay Z v c B) = relay Z v c B := by
  apply mesh_invariant
  intro z
  rw [mem_relay,mem_relay]
  rcases g.advance c z with hz|hz
  · rw [hz]
  rw [hz]
  exact (stay hc (ht _)).symm

omit [Fintype α] in
theorem Returns.cycle {π : Wiring p} {g : Perm α} (ht : Returns g Z π)
    (h : π.SameCycle a b) : g.SameCycle (Z a) (Z b) :=
  follow (A := fun j => g.SameCycle (Z a) (Z j)) .rfl h fun _ hi => hi.trans (ht _)

theorem brief_closed {F : ℕ} (hb : briefAt D (mesh (D.run c) P) c F)
    (ha : ordinary (D.run c) P F) (hx : x ∈ P) :
    briefAt (reconnect D P x c) (remnant D P x c) c F := by
  let g := (reconnect D P x c).run c
  intro z hz
  change #(loop g z) ≤ F
  by_cases ht : z ∈ mesh (D.run c) P
  · rw [← (remnant_parts D hx c).1] at ht
    have he : loop g x = shard (D.run c) P x := close_loop hx rfl
    have hm : z ∈ loop g x := he.symm ▸ (mem_union.mp ht).resolve_left hz
    rw [← loop_eq (mem_loop.mp hm),he]
    exact ha x hx
  suffices loop (D.run c) z = loop g z by rw [← this]; exact hb z ht
  refine loop_same fun y hy => ?_
  have hn {a} (ha : a ∈ P) : D.run c y ≠ a := by
    intro e
    apply ht
    refine mem_mesh.mpr ⟨a,ha,?_⟩
    rw [← e,Perm.sameCycle_apply_left]
    exact (mem_loop.mp hy).symm
  exact (swap_apply_of_ne_of_ne (hn hx) (hn (next_mem _ hx))).symm

open Atlas.Stack
variable {n m N M' F : ℕ} {G : Switches ι (Port n N M')} {I : Fin p ↪ Port n N M'}
  {V : Toss ι → Port n N M' → Fin p}

theorem Returns.brief (h : Returns (D.run c) Z (σ c)) (g : SectionMap G I σ V)
    (hI : ∀ c z, ∃ l < week m N M', (G.run c ^ l) (I (V c z)) = z)
    (hb : briefAt D B c F) :
    Brief (G.run c) (relay Z V c B) (week m N M' * F) := by
  intro z hz
  let U := loop (D.run c) (Z (V c z))
  let : Nonempty (Fin p) := ⟨V c z⟩
  let f := fun t : ℕ × α => (G.run c ^ t.1) (I (Function.invFun Z t.2))
  have ht : visits (G.run c) z ⊆ ((range (week m N M')) ×ˢ U).image f := by
    intro w hw
    have hs : Z (V c w) ∈ U := mem_loop.mpr
      (h.cycle ((g.strand c w z).mp (mem_filter.mp hw).2.2).symm)
    obtain ⟨l,hl,he⟩ := hI c w
    refine mem_image.mpr ⟨(l,Z (V c w)),mem_product.mpr ⟨mem_range.mpr hl,hs⟩,?_⟩
    dsimp only [f]
    rw [Function.leftInverse_invFun Z.injective (V c w)]
    exact he
  refine (card_le_card ht).trans (card_image_le.trans ?_)
  rw [card_product,card_range]
  exact Nat.mul_le_mul_left _ (hb _ (fun hh => hz ⟨z,mem_relay.mpr hh,.rfl⟩))

end Mott.Wind.Resolvent
