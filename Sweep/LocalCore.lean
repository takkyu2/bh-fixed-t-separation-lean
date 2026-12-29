module

public import Sweep.LocalSite

/-! # Nearby core labels on the patch unaffected by a remote swap -/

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
    (hs : Surround ℓ X o U₀ (scope M (U₀+δ)) R) (hx : ∀ z, G.region z = X (q z))
    (hb : D.Built) (he : shortAt D s o K 1) (hk : R+4*δ+2 ≤ K)

include h a₀ hs hx hb he hk

theorem core_value [NeZero L] (j : Fin m) (hJ : Crowded s J)
    (hw : width (U₀+δ) ≤ L) (hm : width (U₀+δ)^3 * J ≤ M) (hr : U₀+δ+1 ≤ R)
    (hy : x ∈ corePart D M (mesh (D.run c) P)) (hd : separation o (s x) ≤ U₀+δ+1)
    (hf : constantHere D (mesh (D.run c) P) s o (R+4*δ+2) f) :
    f x = G.fullShade ℓ A₀ (relay Z V c (mesh (D.run c) P)) c (fun z => f (Z (V c z))) j 0 := by
  let B := mesh (D.run c) P
  let z := I (u c x)
  have hz : G.region z = X (s (Z (u c x))) := by rw [hx]; unfold z; rw [h.start]
  have ha : Atlas.Stack.ample ℓ (G.region z) := by
    rw [hz]
    apply hs.center
    have hh := h.actual x
    rw [sep_symm] at hh
    have hh' := sep_triangle o (s x) (s (Z (u c x)))
    unfold scope
    omega
  have h₁ := core_subset D M _ hy
  have hl : Live (G.machine.run c) (relay Z V c B) z :=
    (h.physical.live h.virtual rfl z).mpr (by
      unfold z
      rw [h.virtual.origin,h.physical.start_mem rfl]
      exact h₁)
  have h₂ : f x = f (Z (V c z)) := by
    unfold z
    rw [h.virtual.origin]
    exact h.section_value hb he hk hf h₁ (hd.trans hr)
  rw [h₂]
  by_contra hn
  obtain ⟨T,hT,hz',ht⟩ := a₀.trap (h.painted hs hx hb he hk hf) ha hl (j := j) hn
  rw [h.physical.relay_mesh h.virtual rfl] at hT
  have hi := h.physical.projected h.virtual rfl h.distinct hT
  have h₃ := (mem_filter.mp hy).2 _ (hi.all_settings hb rfl) (mem_relay.mpr hz')
  apply not_lt_of_ge _ h₃
  refine (packed_set hw hJ (o := s (Z (u c x))) ?_).trans hm
  intro y hy'
  have hn' := ht _ (mem_relay.mp hy')
  rw [hz,hx,h.start] at hn'
  exact (sep_triangle _ _ _).trans (Nat.add_le_add
    (hs.near _ _ (hn'.mono (by omega))) (h.actual _))

end NearAlignment

end Mott.Wind.Resolvent
