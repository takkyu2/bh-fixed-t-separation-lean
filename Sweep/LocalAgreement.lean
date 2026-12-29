module

public import Sweep.LocalCore
public import Sweep.LocalCopy

/-! # Local agreement for short edges near the aligned sections -/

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

theorem agrees [NeZero L] (j : Fin m) (hJ : Crowded s J)
    (hw : width (U₀+δ) ≤ L) (hm : width (U₀+δ)^3 * J ≤ M) (hr : U₀+δ+1 ≤ R)
    (hl : 2*scope M (U₀+δ) ≤ L) (hk' : U₀+δ+M+2 ≤ K) :
    agreement D (mesh (D.run c) P) s M (U₀+δ) (R+4*δ+2) o := by
  obtain ⟨z,hz,hd,h₁⟩ := h.found_near a₀ hs hx j (y := o) (by simp)
  let x := Z (V c z)
  let B := mesh (D.run c) P
  have ht : x ∈ corePart D M B := by
    by_contra hn
    have hb' := isle_card D (mem_sdiff.mpr ⟨hz,hn⟩)
    obtain ⟨y,hy⟩ := other_site o hl
    obtain ⟨w,hw',hd',h₂⟩ := h.found_near a₀ hs hx j hy.le
    let a := Z (V c w)
    let f := fun b => flag (b ∈ isle D B x)
    have hf : constantHere D B s o (R+4*δ+2) f := isle_constant hb rfl s o _ x
    have hh := h.painted hs hx hb he hk hf
    have ha : a ∈ isle D B x := by
      by_contra ht'
      have h₃ : flag (a ∈ isle D B x) = flag (x ∈ isle D B x) :=
        (h₂ _ hh).trans (h₁ _ hh).symm
      rw [flag_zero ht',flag_one (at_isle D hz)] at h₃
      exact zero_ne_one h₃
    have h₄ : separation (s x) (s a) ≤ M := (he.radius hb rfl (by
      change separation o (s x) ≤ U₀+δ at hd
      change #(isle D B x) ≤ M at hb'
      change separation o (s x) + #(isle D B x) ≤ K
      omega) hz ha).trans hb'
    have h₅ := sep_triangle o (s x) y
    have h₆ := sep_triangle (s x) (s a) y
    change separation o (s x) ≤ U₀+δ at hd
    change separation y (s a) ≤ U₀+δ at hd'
    rw [sep_symm] at hd'
    unfold scope at hy
    omega
  refine ⟨x,ht,hd,?_⟩
  intro y hy hy' f hf
  exact (h₁ _ (h.painted hs hx hb he hk hf)).trans
    (h.core_value a₀ hs hx hb he hk j hJ hw hm hr hy hy' hf).symm

end NearAlignment

end Mott.Wind.Resolvent
