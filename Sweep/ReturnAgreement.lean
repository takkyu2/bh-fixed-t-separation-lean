module

public import Sweep.ReturnLocal

/-! # Transfer of patch agreement through a distant change of the return permutation -/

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
variable {t : β → Site L} {δ k : ℕ}

variable {K : ℕ} {D' : Switches ι α} {P' : Finset α}
open BoxGrid Atlas Atlas.Stack
variable {n m N H F U₀ : ℕ} {ℓ : Layout H} {X : Site L → Point}
  {G : Stack ι (Fin m) n N F H} {A₀ : Fin m → Point → Prop}
  {I : Fin p ↪ Port n N F} {V : Toss ι → Port n N F → Fin p}
  {q : Port n N F → Site L} {j : Fin m} {z₀ : Port n N F}


open Mott.Patch


namespace AlignedAt
variable {E₀ : Switches ι (Port n N F)}
  (h : AlignedAt D E₀ Z I σ u V s q c δ)
include h

theorem agrees_after [NeZero L] (hb : D.Built) (he : Embedded D s q₃)
    (hc : mesh ((redirect D (swap x y)).run c) P = B)
    (hf : farBoth (s x) (s y) (exclusion δ K) o)
    (ha : a = outlet D σ u c x) (hb' : b = outlet D σ u c y)
    (hg : ∀ d, G.machine.run d =
      @swap (Port n N F) (fun i j => propDecidable (i = j)) (I a) (I b) * E₀.run d)
    (hp : G.planted ℓ A₀ (relay Z V c B) c)
    (hs : Surround ℓ X o U₀ (scope M (U₀+δ)) R) (hx : ∀ z, G.region z = X (q z))
    (j : Fin m) (hJ : Crowded s J) (hw : width (U₀+δ) ≤ L)
    (hm : width (U₀+δ)^3 * J ≤ M) (hr : U₀+δ+1 ≤ R)
    (hl : 2*scope M (U₀+δ) ≤ L) (hk : R+4*δ+3 ≤ K) (hk' : U₀+δ+M+2 ≤ K) :
    closeAgreement (redirect D (swap x y)) B s M (U₀+δ) (R+4*δ+2) o := by
  have hn := h.rewired (E' := G.machine) he hf ha hb' hg
  have hd := h.coincide he hf hc ha hb'
  let H := redirect D (swap (Z a) (Z b))
  have ht : Returns ((redirect D (swap x y)).run c) Z (crossed σ a b c) := by
    rw [ha,hb']
    exact h.physical.returns _ _ _
  have hs' : mesh (H.run c) (relay Z u c B) = relay Z u c B := ht.mesh_eq hc hn.physical
  have hh : relay Z V c (mesh (H.run c) (relay Z u c B)) = relay Z V c B := by
    rw [hs']
    ext z
    rw [mem_relay,mem_relay,mem_relay,h.physical.origin]
  have hp' : G.planted ℓ A₀ (relay Z V c (mesh (H.run c) (relay Z u c B))) c := by rwa [hh]
  have hu := hn.agrees (G := G) (P := relay Z u c B) hp' hs hx (redirect_built _ hb _)
    hd.left (by omega) j hJ hw hm hr hl hk'
  apply hd.agrees (redirect_built _ hb _) (redirect_built _ hb _) hs' hc _ hk' (by omega)
  change agreement H (mesh (H.run c) (relay Z u c B)) s M (U₀+δ) (R+4*δ+2) o at hu
  rwa [hs'] at hu

end AlignedAt

end Mott.Wind.Resolvent
