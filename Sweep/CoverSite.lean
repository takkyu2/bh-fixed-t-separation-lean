module

public import Sweep.CoverLabel

/-! # Every comparison neighborhood contains a pin or a contact with another arc -/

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


theorem cover_site (hb : D.Built) (he : Embedded D s q₃)
    (ha : agreement D (mesh (D.run c) P) s m r R o)
    (hg : ∀ x ∈ P, farBoth (s x) (s (nextPin (D.run c) P x)) H o →
      closeAgreement (reconnect D P x c) (remnant D P x c) s m r R o) :
    ∃ z ∈ P ∪ rims D P c, separation o (s z) ≤ repairedRange H r R + 1 := by
  by_contra! hh
  have hH : H ≤ repairedRange H r R + 1 := by
    unfold repairedRange shellRange offsetRange reserve; omega
  have hR : R+1 ≤ repairedRange H r R + 1 := by unfold repairedRange; omega
  obtain ⟨x,hx,hs,ht⟩ := ha
  obtain ⟨a,ha⟩ := (mem_mesh.mp (core_subset _ _ _ hx)).arc
  have hp (u : α) (hu : u ∈ P) : H < separation o (s u) :=
    hH.trans_lt (hh _ (mem_union_left _ hu))
  obtain ⟨y,hy,hy',_⟩ := hg a ha.mem ⟨hp _ ha.mem,hp _ (next_mem _ ha.mem)⟩
  have hy₀ := residual_nested hb ha.mem c m hy
  have hn : y ∉ shard (D.run c) P a :=
    disjoint_left.mp (remnant_parts D ha.mem c).2 (core_subset _ _ _ hy)
  have hv := ht y hy₀ (Nat.le_succ_of_le hy') _
    (steady_near hb he (fun z hz => hR.trans_lt (hh z hz)) a)
  rw [flag_one (mem_shard.mpr ha),flag_zero hn] at hv
  exact one_ne_zero hv

omit [Fintype α] in
theorem cover_count [NeZero L] (s : α → Site L) (hw : width h ≤ L) (A : Finset α)
    (ha : ∀ o, ∃ z ∈ A, separation o (s z) ≤ h) :
    L^3 ≤ #A * width h ^ 3 := by
  let T := fun z => Mott.Tags.ball (s z) h
  have ht (z) : #(T z) ≤ width h ^ 3 := by
    simpa only [sheet,card_product,card_univ,Fintype.card_fin,zero_add,one_mul]
      using Mott.Tags.ball_count hw (s z) 0
  have he : (univ : Finset (Site L)) ⊆ A.biUnion T := by
    intro o _
    obtain ⟨z,hz,h⟩ := ha o
    exact mem_biUnion.mpr ⟨z,hz,Mott.Tags.mem_ball.mpr ((sep_symm _ _).trans_le h)⟩
  rw [← Mott.site_card,← card_univ]
  exact (card_le_card he).trans (card_biUnion_le.trans ((sum_le_sum fun z _ => ht z).trans_eq
    (by rw [sum_const,smul_eq_mul])))

end Mott.Wind.Resolvent
