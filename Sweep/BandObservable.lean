module

public import Sweep.BandChoice

/-! # The low-frequency observable is independent of all auxiliary length tests -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {E U Ω : Type} {n m k L : ℕ}

variable {τ : Type} {p d K : ℕ} [NeZero K]

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable [NeZero L] [NeZero (3*H)]

open Atlas
variable {r h w : ℝ} {ℓ : Layout H}
open Calendar
variable {Q V : ℕ} {s q D : ℝ}
  {T : Timing s r q V Q b d m w}


variable {u : Wind.Resolvent.Cutoffs} {l₀ l J F m₀ m₁ : ℕ} {η D₀ : ℝ}


variable {κ : ℕ}
open Cylinder
open scoped Fin.NatCast


open Wind.Resolvent Stack Short
namespace MeshLaw
open Wind.Twin Wind.Full

variable {H₁ : ℕ} {r₀ ρ : ℝ}
open Wind Wind.Recorder

open Spatial Catalogue
variable {A : Bands}


def lowMesh (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m)
    (L K n : ℕ) (ρ s₀ : ℝ) :=
  if hh : 2 ≤ K ∧ L^3 ≤ K ∧ 3 ≤ L ∧ 0 ≤ w ∧ 0 < ρ ∧ ρ ≤ 1/2 then
    letI : NeZero L := ⟨by omega⟩
    letI : NeZero K := ⟨by omega⟩
    (bondLaw L K n m T.mesh.pos.le hh.2.2.2.1).eval fun z =>
      if h0 : canonW (L^3) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) z ≠ 0 then
        let B := registerFilm (E.book T.blocks.calendar) hh.1 hh.2.2.1 hh.2.1 h0
        (spool B.slots B.z).eval fun π =>
          retainedLow (smallCircuit B (B.straight π)) (uniformPins _ hh.2.2.2.2.1 hh.2.2.2.2.2)
            s₀ B.floorSite B.floorStep
      else 0
  else 0

theorem lowMesh_eq (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m)
    (hp : L^3 ≤ K) (hk : 2 ≤ K) (hL : 3 ≤ L) (n : ℕ) (hw : 0 ≤ w) (hA : A.Fits L) :
    lowMesh T E L K n A.r A.R = bandMesh T E hp hk hL n T.mesh.pos.le hw hA := by
  rw [lowMesh,dite_eq_left ⟨hk,hp,hL,hw,hA.small,hA.upper⟩]
  rfl

end MeshLaw

end Mott
