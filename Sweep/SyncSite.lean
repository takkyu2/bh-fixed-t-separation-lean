module

public import Sweep.SyncLeg

/-! # Every interior site has a surviving label in the common component -/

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

open BoxGrid Atlas Atlas.Stack
variable {n m N H F U₀ : ℕ} {ℓ : Layout H} {X : Site L → Point}
  {G : Stack ι (Fin m) n N F H} {A₀ : Fin m → Point → Prop}
  {I : Fin p ↪ Port n N F} {V : Toss ι → Port n N F → Fin p}
  {q : Port n N F → Site L} {j : Fin m} {z₀ : Port n N F}

structure Surround (ℓ : Layout H) (X : Site L → Point) (o : Site L) (U r R : ℕ) : Prop where
  center : ∀ y, separation o y ≤ r → Atlas.Stack.ample ℓ (X y)
  outer : ∀ y, X y ∈ ℓ.blocks → separation o y ≤ R
  near : ∀ x y, Near (31*ℓ.b^ℓ.n) (X x) (X y) → separation x y ≤ U

theorem other_site (o : Site L) (hL : 2*r ≤ L) : ∃ y, separation o y = r := by
  have hs : ∃ u : Fin L, ringSep (o 0) u = r := by
    by_cases hx : (o 0).val + r < L
    · exact ⟨⟨_,hx⟩,by unfold ringSep Nat.dist; dsimp; omega⟩
    refine ⟨⟨(o 0).val - r,by omega⟩,?_⟩
    unfold ringSep Nat.dist; dsimp; omega
  obtain ⟨u,hu⟩ := hs
  refine ⟨Function.update o 0 u,?_⟩
  change ∑ i, ringSep (o i) (Function.update o 0 u i) = r
  rw [sum_eq_single 0,Function.update_self,hu]
  · intro i _ hi
    rw [Function.update_of_ne hi]
    simp [ringSep]
  simp

namespace AlignedAt
variable (h : AlignedAt D G.machine Z I σ u V s q c δ)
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
theorem painted (hb : D.Built) (he : Embedded D s q₃)
    (hf : constantHere D (mesh (D.run c) P) s o (R+4*δ+2) f) :
    G.painted ℓ (relay Z V c (mesh (D.run c) P)) c (fun w => f (Z (V c w))) := by
  intro z hz
  rw [hx] at hz
  exact h.dye hb G.clock.toBuilt he hf (hs.outer _ hz)
end AlignedAt

end Mott.Wind.Resolvent
