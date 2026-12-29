module

public import Sweep.GateReady

/-! # Physical patch agreement after closing any one of the probed arcs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero (3*H)] [NeZero p] [DecidableEq τ]
  (ha : B.Aligned π) (g : Garden H L) (off : Site L) (w : Fin (k+1) → Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A₀ : Fin (k+1) → Point → Prop}


open Stack Wind.Resolvent Sweep.Chain
variable {D : Calendar τ l₀ d} {c : Toss B.Mark} {l F m₀ : ℕ}


variable {a₁ a₂ : Fin p}
  {V : Toss B.Mark → Port ((k+1)*p) N M → Fin p}

variable [Fintype τ] {P : Finset (activeFilm B)} {x : activeFilm B} {o : Site L}

def gateRadius (ℓ : Layout H) (k N M : ℕ) :=
  AlignedAt.exclusion (travelBound k N M (inRadius ℓ)) (rangeOut ℓ k N M + 1)

def placed := Wind.Resolvent.place B.chart.site (activeFilm B)

set_option maxHeartbeats 1200000 in
omit [NeZero (3*H)] in
theorem gate_agree (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i)))) (hz : ℓ.zoned L)
    (hr : margins ℓ (scope m₀ (rangeIn ℓ k N M)))
    (hw : Mott.Patch.width (rangeIn ℓ k N M) ≤ L)
    (hm : Mott.Patch.width (rangeIn ℓ k N M)^3 * J ≤ m₀)
    (hl : 2*scope m₀ (rangeIn ℓ k N M) ≤ L)
    (he : ∀ off, B.established h α ha g off ℓ (week (k+1) N M * F) c)
    (hg : ∀ off a b, B.gateReady h α ha g off ℓ (week (k+1) N M * F) a b c)
    (hJ : Crowded B.placed J)
    (hx : x ∈ P)
    (hf : briefAt (smallCircuit B π) (Wind.Resolvent.mesh ((smallCircuit B π).run c) P) c F)
    (ht : ordinary ((smallCircuit B π).run c) P F)
    (hu : farBoth (B.placed x) (B.placed (nextPin ((smallCircuit B π).run c) P x))
      (gateRadius ℓ k N M) o) :
    closeAgreement (reconnect (smallCircuit B π) P x c) (remnant (smallCircuit B π) P x c)
      B.placed m₀ (rangeIn ℓ k N M) (rangeOut ℓ k N M) o := by
  let D₀ := smallCircuit B π
  let y := nextPin (D₀.run c) P x
  let σ := fun d => turn (B.contacts.replace d π)
  let a := outlet D₀ σ (pathLabel B π) c x
  let b := outlet D₀ σ (pathLabel B π) c y
  let off := placeCenter ℓ (scope m₀ (rangeIn ℓ k N M)) o
  obtain ⟨A₀,w,hd,hH,hM,hk,hc,htest⟩ := hg off a b
  let G := B.swappedStack h α ha g off w a b
  obtain ⟨V,hV,ht'⟩ := (B.shifted_time h α ha g off w hcal ho).section_map
  have hh := B.all_bands h α ha g hz hr he
  have h₁ := B.film_aligned h (B.framed h hcal) ha c hh α hV ht'
  have h₂ := active_embedding B ha.follows
  have h₃ := h₁.remote_labels h₂ (x := x) (y := y)
    (K := rangeOut ℓ k N M + 1) (o := o) hu
  have hs := hr.surround hz o
  have hp : G.Passage ℓ A₀ :=
    B.swapped_passage h α ha g off w (B.framed h hcal) hz hd hs h₁.step (by
      rw [h₁.start,h₁.start]
      exact h₃.weaken (by unfold rangeOut; omega))
  have h₄ := B.swapped_run h α ha g off w a b
  have h₅ := hV.rewire (D' := G.machine) h₄
  have h₆ := B.swapped_trail h α ha g off w hcal ho hV a b
  have h₇ := ((film_map B π).returns c x y).brief h₅ h₆ (brief_closed hf ht hx)
  have h₈ : G.planted ℓ A₀ (Wind.Resolvent.relay (rowLabel B) V c (remnant D₀ P x c)) c :=
    ⟨hp,(B.swapped_time h α ha g off w hcal ho a b).tags,hH,hM,hk,hc,htest _ h₇⟩
  have hb : D₀.Built := compressed_built _ (B.contacts.built _) (active_contacts B π)
  have hv := hr.enough
  unfold scope rangeIn at hv
  exact h₁.agrees_after (G := G) (P := @Finset.erase _ (fun i j => propDecidable (i = j)) P x) (x := x) (y := y)
    (K := rangeOut ℓ k N M + 1) hb h₂ rfl hu rfl rfl h₄ h₈ hs (fun _ => rfl)
    0 hJ hw hm (by omega) hl (by unfold rangeOut; omega) (by unfold rangeOut; omega)

end Book
end Mott
