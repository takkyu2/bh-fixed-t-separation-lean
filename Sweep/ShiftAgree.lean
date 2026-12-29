module

public import Sweep.ShiftReady
public import Sweep.MarkFilm

/-! # From simultaneous translated clock events to the physical path estimates -/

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


omit [NeZero (3*H)] in
theorem established_crop (he : B.established h α ha g off ℓ T c)
    (hl : l ≤ ℓ.d) (hn : ℓ.n ≤ l) (i : ℓ.Index l) :
    B.established h α ha g off (ℓ.crop hn i) T c := by
  obtain ⟨A₀,w,hr,hg⟩ := he
  exact ⟨fun j => ℓ.useful (A₀ j),w,fun _ _ hx => hr _ _ (accepted hx),
    fun P hp => (hg _ hp).crop hl hn i⟩

omit [NeZero (3*H)] in
theorem all_bands (hz : ℓ.zoned L) (hm : margins ℓ R)
    (he : ∀ off, B.established h α ha g off ℓ T c) :
    B.boundedBands h (inRadius ℓ) := by
  refine ⟨inRadius_pos ℓ,?_⟩
  intro b x
  have hh := (hm.surround hz x).center x (by simp)
  exact B.established_vigil h α ha g _ hz hh (he _) b

def rangeIn (ℓ : Layout H) (k N M : ℕ) := inRadius ℓ + travelBound k N M (inRadius ℓ)
def rangeOut (ℓ : Layout H) (k N M : ℕ) :=
  outRadius ℓ + 4 * travelBound k N M (inRadius ℓ) + 2

variable [Fintype τ] {P : Finset (activeFilm B)}

omit [NeZero (3*H)] in
theorem established_agree (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i)))) (hz : ℓ.zoned L)
    (hr : margins ℓ (scope m₀ (rangeIn ℓ k N M)))
    (hw : Mott.Patch.width (rangeIn ℓ k N M) ≤ L)
    (hm : Mott.Patch.width (rangeIn ℓ k N M)^3 * J ≤ m₀)
    (hl : 2*scope m₀ (rangeIn ℓ k N M) ≤ L)
    (he : ∀ off, B.established h α ha g off ℓ (week (k+1) N M * F) c)
    (hJ : Crowded (Wind.Resolvent.place B.chart.site (activeFilm B)) J)
    (hf : briefAt (smallCircuit B π) (Wind.Resolvent.mesh ((smallCircuit B π).run c) P) c F)
    (o : Site L) :
    agreement (smallCircuit B π) (Wind.Resolvent.mesh ((smallCircuit B π).run c) P)
      (Wind.Resolvent.place B.chart.site (activeFilm B)) m₀ (rangeIn ℓ k N M)
        (rangeOut ℓ k N M) o := by
  have hh := B.all_bands h α ha g hz hr he
  let off := placeCenter ℓ (scope m₀ (rangeIn ℓ k N M)) o
  obtain ⟨A₀,w,_,hg⟩ := he off
  let G := B.shiftedStack h α ha g off w (Lane.next k (turn π))
  obtain ⟨V,hV,ht⟩ := (B.shifted_time h α ha g off w hcal ho).section_map
  have ha' := B.film_aligned h (B.framed h hcal) ha c hh α hV ht
  have hs := (film_map B π).unfold_brief hV ht rfl hf
  have hb : (smallCircuit B π).Built :=
    compressed_built _ (B.contacts.built _) (active_contacts B π)
  have hx (z) : G.region z = district H off (B.stops h π z) := rfl
  have hv : rangeIn ℓ k N M+1 ≤ outRadius ℓ := by
    have hu := hr.enough
    unfold scope at hu
    omega
  exact AlignedAt.agrees (G := G) ha' (hg _ hs) (hr.surround hz o) hx hb
    (active_embedding B ha.follows) 0 hJ hw hm hv hl

end Book
end Mott
