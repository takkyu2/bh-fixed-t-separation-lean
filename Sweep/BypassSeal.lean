module

public import Sweep.BypassWalk

/-! # A unique missing edge cannot carry the boundary of an invariant cut -/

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


open Mott.Patch
variable {A₁ : Finset α} {h m n k : ℕ} {p₁ p₂ : Site L}


def oneExit (D : Switches ι α) (B : Finset α) (s : α → Site L) :=
  ∃ z, ∀ w x, x ∈ B → D.run w x ∈ B → D.run w x ≠ z → separation (s x) (s (D.run w x)) ≤ 1

theorem oneExit.opened (he : Embedded D s q₃) (hx : x ∈ P) (c : Toss ι) :
    oneExit (reconnect D P x c) (remnant D P x c) s := by
  let y := nextPin (D.run c) P x
  let H := reconnect D P x c
  have hh : x ∉ remnant D P x c := (close_iff hx (next_mem (D.run c) hx) (D.run c)).mpr rfl
  refine ⟨y,fun w z _ hz hn => ?_⟩
  have hx' : H.run w z ≠ x := fun h => hh ((congrArg (· ∈ remnant D P x c) h).mp hz)
  have ht : H.run w z = D.run w z := by
    have ha : swap x y (H.run w z) = D.run w z := by
      change swap x y (swap x y (D.run w z)) = _
      simp
    rwa [swap_apply_of_ne_of_ne hx' hn] at ha
  change separation (s z) (s (H.run w z)) ≤ 1
  rw [ht]
  exact he.1 w z

theorem single_exit {g : Perm α} (hc : mesh g B = B) (hs : C ⊆ B) (y : α)
    (he : ∀ z, z ∈ B → g z ≠ y → (g z ∈ C ↔ z ∈ C)) (x : α) :
    g x ∈ C ↔ x ∈ C := by
  by_cases hx : x ∈ B
  swap
  · exact iff_of_false (fun h => hx ((closed hc _).mp (hs h))) (fun h => hx (hs h))
  by_cases hy : g x = y
  swap
  · exact he x hx hy
  let t := fun z => flag (z ∈ C)
  have hh := rotate hc t
  have h₁ : ∑ z ∈ B.erase x, t (g z) = ∑ z ∈ B.erase x, t z := by
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hn,hz⟩ := mem_erase.mp hz
    exact congrArg flag (propext (he z hz (hy ▸ g.injective.ne hn)))
  rw [← sum_erase_add B _ hx,← sum_erase_add B t hx,h₁] at hh
  have h₂ := add_left_cancel hh
  unfold t at h₂
  by_cases h : g x ∈ C <;> by_cases h' : x ∈ C <;> simp_all [flag]

theorem seal_short (hb : D.Built) (he : oneExit D B s) (hs : A₁ ⊆ B)
    (hh : ∀ w z, z ∈ B → D.run w z ∈ B → separation (s z) (s (D.run w z)) ≤ 1 →
      (D.run w z ∈ A₁ ↔ z ∈ A₁)) : sealedPart D B A₁ := by
  obtain ⟨y,hy⟩ := he
  have h (c) (hc : mesh (D.run c) B = B) := single_exit hc hs y (fun z hz hn =>
    hh c z hz ((closed hc z).mpr hz) (hy c z hz ((closed hc z).mpr hz) hn))
  intro c hc
  refine ⟨hs,h c hc,fun i hl hr => ?_⟩
  have ht := h _ (mesh_invariant (complement_closed D hb hc)) (D.left i)
  rw [(complement_pair D hb c hl hr).1,h c hc] at ht
  exact ht.symm

end Mott.Wind.Resolvent
