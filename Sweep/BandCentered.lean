module

public import Sweep.BandMesh
public import Sweep.FoldClosed

/-! # The record estimate at the canonical density for every sufficiently large film -/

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


omit [NeZero (3*H)] in
theorem subtotal_filled {s' : ℝ} (hw' : MeshSize s' r w m) (hL : 3 ≤ L)
    (hk : 2 ≤ K) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (hA : A.Fits L) {I c : ℕ} (hi : A.radius ≤ I)
    (hl : largeEnough m (((m+1:ℕ):ℝ) * w) (rootVol L))
    (ha : 0 < c) (hz : Patch.width (2*I+1) ≤ L) (hb : 2 * Patch.width (3*c+A.radius) ≤ L)
    (hs : 6 * (c:ℝ) ≤ A.R) [Fintype τ] [DecidableEq τ] (cal : Calendar τ m d) (n : ℕ) :
    (bondLaw L K n m hr hw).eval (fun z =>
      Bands.subtotal hA hk cal (pieces (cubicGraph L) z)) ≤
      26 * A.unitBill L m I c (((m+1:ℕ):ℝ) * w) := by
  have Hd := cubic_dilute (K := K) (n := n) (m := m) hL hr
    (hw'.small.trans (strength_le hw'.upper)) hw'.lower
  obtain ⟨μ,hμ,hz'⟩ := Hd.center hk
  let P := hw'.law hL (hμ.trans (by norm_num)) n
  rw [← elapsed_eq n] at hl ⊢
  rw [bond_filled P Hd hr hw]
  exact Bands.subtotal_bound hA Hd hi hμ hz' hl (rootVol_sq L) ha hz hb hs hk cal

end MeshLaw

end Mott
