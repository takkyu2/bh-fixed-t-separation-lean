module

public import Sweep.TileConnect

/-! # The time strips certify local connectivity throughout the film -/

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

open Mott.Patch
variable {m₁ : ℕ} {η : ℝ}

set_option maxHeartbeats 1000000 in
omit [NeZero (3*H)] in
theorem gate_tiles (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i)))) (hz : ℓ.zoned L)
    (hs : GateSizes ℓ k N M l J m₀ m₁ L η)
    (he : ∀ off, B.established h α ha g off ℓ (week (k+1) N M * F) c)
    (hJ : Crowded B.placed J) :
    ¬loose (smallCircuit B π) B.placed (gateCost ℓ k N M l J) m₁ F c := by
  let i : ℓ.Index l := 0
  let ℓ' := ℓ.crop hs.below i
  have hr : margins ℓ' (scope m₀ (rangeIn ℓ' k N M)) := hs.room
  have h₁ : 2 * scope m₀ (rangeIn ℓ k N M) ≤ L := by
    have := hs.nested
    have hh := hs.fits
    unfold scope at *
    omega
  have h₂ : width (rangeIn ℓ k N M) ≤ L := by
    have := inRadius_pos ℓ
    unfold width rangeIn
    unfold scope rangeIn at h₁
    omega
  have hb : (smallCircuit B π).Built :=
    compressed_built _ (B.contacts.built _) (active_contacts B π)
  have he' := fun off => B.established_crop h α ha g off (he off) hs.above hs.below i
  have hz' := hz.crop hs.above hs.below i
  rintro ⟨P,hf,hn⟩
  exact hn (connected_grid (H := gateAt ℓ k N M l) (R := outerAt ℓ k N M l) (m := m₀)
    hb rfl (active_embedding B ha.follows) hJ
    (B.established_agree h α ha g hcal ho hz' hr h₂ hs.sites h₁ he' hJ hf)
    hs.area hs.shell hs.nested hs.fits rfl)

end Book
end Mott
