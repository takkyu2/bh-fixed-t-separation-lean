module

public import Sweep.TouchRate
public import Sweep.GateSound

/-! # Restricting a sealed set after detaching an arc never enlarges its components -/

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

variable {H K : ℕ} {v₁ v₂ : Site L} {l : Site L → α}



variable {F : ℕ} {u : α}


theorem restrict_closed (hb : D.Built) (hx : x ∈ P)
    (hs : sealedPart D (mesh (D.run c) P) A₁) :
    sealedPart (reconnect D P x c) (remnant D P x c) (A₁ ∩ remnant D P x c) := by
  let H := reconnect D P x c
  let y := nextPin (D.run c) P x
  let B := mesh (D.run c) P
  let U := remnant D P x c
  have hu : U ⊆ B := (subset_union_left.trans_eq (remnant_parts D hx c).1)
  have hi := hs c (mesh_invariant (closed (P := P) rfl))
  have ht : mesh (H.run c) (P.erase x) = U := rfl
  have he : Isolated H U (A₁ ∩ U) c := by
    refine ⟨inter_subset_right,single_exit (mesh_invariant (closed ht))
      inter_subset_right y ?_,fun i hl hr => ?_⟩
    · intro z hz hn
      have h₁ : H.run c z ∈ U := (closed ht _).mpr hz
      have h₂ : H.run c z ≠ x := by
        intro h
        exact disjoint_left.mp (remnant_parts D hx c).2 (show x ∈ U by rw [← h]; exact h₁) (shard_self _ hx)
      have hg : H.run c z = D.run c z := by
        have ha : swap x y (H.run c z) = D.run c z := by
          change swap x y (swap x y (D.run c z)) = _
          simp
        rwa [swap_apply_of_ne_of_ne h₂ hn] at ha
      simp only [mem_inter,h₁,hz,and_true]
      rw [hg,hi.2.1]
    simp only [mem_inter,hl,hr,and_true]
    exact hi.2.2 i (hu hl) (hu hr)
  exact he.all_settings (redirect_built D hb _) ht

theorem residual_nested (hb : D.Built) (hx : x ∈ P) (c : Toss ι) (m : ℕ) :
    corePart (reconnect D P x c) m (remnant D P x c) ⊆ corePart D m (mesh (D.run c) P) := by
  intro y hy
  obtain ⟨hu,hh⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨(remnant_parts D hx c).1 ▸ mem_union_left _ hu,fun A ha hz => ?_⟩
  exact (hh _ (restrict_closed hb hx ha) (mem_inter.mpr ⟨hz,hu⟩)).trans_le
    (card_le_card inter_subset_left)

end Mott.Wind.Resolvent
