module

public import Sweep.LocalLeg

/-! # Patch colours at the distant section -/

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

namespace NearAlignment
variable (h : NearAlignment D G.machine Z I σ u V s q c δ o K)
    (a₀ : G.planted ℓ A₀ (relay Z V c (mesh (D.run c) P)) c)
    (hs : Surround ℓ X o U₀ r R) (hx : ∀ z, G.region z = X (q z))

include h a₀ hs hx

theorem found_near (j : Fin m) {y : Site L} (hy : separation o y ≤ r) :
    ∃ z, Z (V c z) ∈ mesh (D.run c) P ∧ separation y (s (Z (V c z))) ≤ U₀+δ ∧
    ∀ f : Port n N F → ℝ, G.painted ℓ (relay Z V c (mesh (D.run c) P)) c f →
      f z = G.fullShade ℓ A₀ (relay Z V c (mesh (D.run c) P)) c f j 0 := by
  have he := hs.center y hy
  obtain ⟨z,hl,hn,w,hw,hv⟩ := a₀.found he j
  rw [hx] at hn
  refine ⟨z,(h.physical.live h.virtual rfl _).mp hl,
    (sep_triangle _ _ _).trans (Nat.add_le_add (hs.near _ _ hn) ?_),
    fun f hf => a₀.unique hf hw he hv (by decide) hl j⟩
  rw [sep_symm]
  exact h.unfolded _

omit a₀ in
theorem painted (hb : D.Built) (he : shortAt D s o K 1) (hk : R+4*δ+2 ≤ K)
    (hf : constantHere D (mesh (D.run c) P) s o (R+4*δ+2) f) :
    G.painted ℓ (relay Z V c (mesh (D.run c) P)) c (fun w => f (Z (V c w))) := by
  intro z hz
  rw [hx] at hz
  exact h.dye hb G.clock.toBuilt he hk hf (hs.outer _ hz)
end NearAlignment

end Mott.Wind.Resolvent
