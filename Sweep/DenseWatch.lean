module

public import Sweep.DenseBox
public import Sweep.DeckGain

/-! # The protected charts and size test use the same physical orbit -/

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

variable [Fintype τ]
open Wind.Plots

theorem dense_watch
    (hz : ℓ.zoned L) (hw : B.witnessed h b g ℓ i v A₀)
    (hs : suppliedCharts ℓ i A₀) (r : Fin p) {c : Toss B.Mark}
    (hc : allDense (B.course h b α ha g ℓ i v) ℓ A₀ (Lane.initial k N M r) (chartCount ℓ.b) c) :
    (Signal.mk π c i r ha).inspected h b α ℓ := by
  intro ho l hl a ha'
  let F := B.course h b α ha g ℓ i v a
  let U := F.strip_fitTest ℓ (ℓ.useful (A₀ a)) {Lane.initial k N M r} c
  let X : Signal B := ⟨π,c,i,r,ha⟩
  let A : Signal.Deck B N M l₀ := ⟨h,b,α,l,hl,ho⟩
  refine ⟨A₀ a,U,hs.2 a ha',hc a ha',fun s h' => ?_⟩
  have hp : X.examined A g (sh L ℓ i a) (v a) ℓ (fun x => ℓ.useful (A₀ a) x ∧ U x) :=
    ⟨fun _ h' => h'.2.2 h'.2.1 l hl,fun x h' => hw a x h'.2.1⟩
  exact X.row_quality_one hz hp h'

theorem strip_watch (hcal : B.cal = h.book D) (hc : Climb ℓ g₀ u₀ z₀ L)
    (e : CircuitPlan ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε) (hz : ℓ.zoned L)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (i : Axis) (r : Fin p) (ρ : ℝ) :
    (fair B.Mark).law.eval (fun c => markedBox ρ ζ (ℓ.area L (212*u₀))
      (offsetPerm (B.contacts.replace c π) (h.cut b) r)
      (Recut.entry (h.time b 0) B (B.contacts.replace c π))) ≤
        (fair B.Mark).law.event (fun c =>
          (Signal.mk π c i r ha).inspected h b α ℓ ∧
          2*ρ*p < ((orbit (turn (B.contacts.replace c π)) r).card:ℝ)) +
        Plots.charge ℓ i u₀ z₀ (B.atStrip h b α g ℓ i hu) := by
  let E := B.atStrip h b α g ℓ i hu
  by_cases hs : suppliedCharts ℓ i E
  · let i₀ : Fin (M+1) := ⟨1,by have := e.length; have := e.start.duration; omega⟩
    obtain ⟨v,hv,hd⟩ := B.make_rows h b α ha g hcal hc e hu hz i (i₀ := i₀) rfl rfl hs.1
    have ht := reach_density (z := Lane.initial k N M r) hc hd e.amount e.edge
      (a := fun c => offsetPerm (B.contacts.replace c π) (h.cut b) r)
      (Q := fun c => Recut.entry (h.time b 0) B (B.contacts.replace c π)) ρ (by
        intro c
        rw [course,sh,zero_mul,offset_zero]
        exact B.stage_root h b α ha g _ hcal ho _ _)
    rw [Plots.charge,flag_zero (not_not.mpr hs),add_zero,← add_assoc]
    refine ht.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
    apply Weighted.event_mono
    rintro c _ ⟨ht',hsize⟩
    refine ⟨B.dense_watch h b α ha g hz hv hs r ht',?_⟩
    exact hsize.trans_le (Nat.cast_le.mpr (Recut.size_moved (h.time b 0) _ _))
  rw [Plots.charge,flag_one hs]
  have ht : 0 ≤ lacks ℓ (212*u₀) (fine u₀) (E 0) := Weighted.event_nonneg _ _
  have hi : 0 ≤ ((chartCount ℓ.b:ℝ)+2)/z₀ := by positivity
  refine le_add_of_nonneg_of_le (Weighted.event_nonneg _ _) ?_
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (mul_nonneg zero_le_two ht) hi))
  refine Weighted.eval_upper _ (fair _).total fun c _ => ?_
  unfold markedBox
  split
  · exact (Weighted.event_le _ _).trans_eq (unif_total _)
  exact zero_le_one

end Book
end Mott

