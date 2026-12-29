module

public import Sweep.StripCharts

/-! # A good voltage chart for each translate of the chosen strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Wind Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) (b : Fin (k+1)) {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero (3*H)] [NeZero p] [DecidableEq τ]
  (ha : B.Aligned π) (g : Garden H L) (off : Site L) (w : Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A : Point → Prop}


variable {ζ : ℝ} {u₀ g₀ z₀ m₀ t₀ : ℕ} {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}
  {v : ℕ → Point → τ → Chime (3*H)} {A₀ : ℕ → Point → Prop}
  {D : Calendar τ l₀ d} {i : Axis} {i₀ : Fin (M+1)}

structure Guarded (ℓ : Layout H) (r : Fin p) (c : Toss B.Mark) (A : Point → Prop) : Prop where
  clear : calm ℓ A
  fit : ∀ X, intact ℓ A X → ∀ u, u ≠ 0 →
    (B.stageAt h b α ha g off w (Lane.next k (turn π))).OpenRow ℓ.B ℓ.K ℓ.a
      {Lane.initial k N M r} c u X
  shows : ∀ X, intact ℓ A X → B.BlockShows h b (sceneAt g off X) (w X)

def linked (ℓ : Layout H) (i : Axis) (r : Fin p) (c : Toss B.Mark) :=
  ∀ a ≤ chartCount ℓ.b, ∃ w A, B.Guarded h b α ha g (sh L ℓ i a) w ℓ r c A

theorem linked_from_rows
    (hw : B.witnessed h b g ℓ i v A₀)
    (hs : allStocked ℓ i A₀) (r : Fin p) {c : Toss B.Mark}
    (hc : covering (B.course h b α ha g ℓ i v) ℓ A₀ (Lane.initial k N M r) (chartCount ℓ.b) c) :
    B.linked h b α ha g ℓ i r c := by
  intro a ha'
  have ht := hc a ha'
  have hh := (hs a ha').1
  let F := B.course h b α ha g ℓ i v a
  exact ⟨v a,interiorMask F ℓ (A₀ a) (Lane.initial k N M r) c,calm_of_two hh ht,
    fun _ hx => (ht.fit hh hx).2,fun X hx => hw a X (ht.fit hh hx).1⟩

variable [Fintype τ]

theorem strip_link (hcal : B.cal = h.book D) (hc : Climb ℓ g₀ u₀ z₀ L)
    (e : CircuitPlan ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε) (hz : ℓ.zoned L)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (i : Axis) (r : Fin p) :
    (fair B.Mark).law.eval (fun c => oneBox ζ (ℓ.area L (212*u₀))
      (offsetPerm (B.contacts.replace c π) (h.cut b) r)
      (Recut.entry (h.time b 0) B (B.contacts.replace c π))) ≤
        (fair B.Mark).law.event (B.linked h b α ha g ℓ i r) +
        fee ℓ i u₀ z₀ (B.atStrip h b α g ℓ i hu) := by
  let E := B.atStrip h b α g ℓ i hu
  by_cases hs : allStocked ℓ i E
  · let i₀ : Fin (M+1) := ⟨1,by have := e.length; have := e.start.duration; omega⟩
    obtain ⟨v,hv,hd⟩ := B.make_rows h b α ha g hcal hc e hu hz i (i₀ := i₀) rfl rfl hs
    have ht := reach_cover (z := Lane.initial k N M r) hc hd e.amount e.edge
      (a := fun c => offsetPerm (B.contacts.replace c π) (h.cut b) r)
      (Q := fun c => Recut.entry (h.time b 0) B (B.contacts.replace c π)) (by
        intro c
        rw [course,sh,zero_mul,offset_zero]
        exact B.stage_root h b α ha g _ hcal ho _ _)
    have hh := (fair B.Mark).law.event_mono (fun c _ =>
      B.linked_from_rows h b α ha g hv hs r (c := c))
    rw [fee,flag_zero (not_not.mpr hs),add_zero,← add_assoc]
    exact ht.trans (add_le_add (add_le_add hh le_rfl) le_rfl)
  rw [fee,flag_one hs]
  have ht : 0 ≤ lacks ℓ (212*u₀) (fine u₀) (E 0) := Weighted.event_nonneg _ _
  have hi : 0 ≤ ((chartCount ℓ.b:ℝ)+2)/z₀ := by positivity
  refine le_add_of_nonneg_of_le (Weighted.event_nonneg _ _) ?_
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (mul_nonneg zero_le_two ht) hi))
  refine Weighted.eval_upper _ (fair _).total fun c _ => ?_
  exact (Weighted.event_le _ _).trans_eq (unif_total _)

end Book
end Mott

