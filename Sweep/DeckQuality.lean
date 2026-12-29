module

public import Sweep.DeckBridge

/-! # From a protected chart to local query success -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind.Signal
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M κ l₀ : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
  {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book (Fin (κ+1) × τ) L K n m p d} {j : B.Mark} {b : Fin (κ+1)}
  {v v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

variable (D : Signal B)

variable {T V k₀ a₀ : ℕ} {f : Site T → Fin ((κ+1)*p)} {u q : Site T} {word : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)} {ρ : ℝ}

variable {A : Deck B N M l₀}

variable {U U' Z Z' : Finset (Port p n m)} {e e' : Samples ℓ}
  {J₁ J₂ : Finset (Samples ℓ)}

def recordOn (A : Deck B N M l₀) (ℓ : Layout H) (s : Site L) (U : Finset (Port p n m)) :=
  U ∩ D.keyOn A H ℓ.B s

def PermitOn (A : Deck B N M l₀) (ℓ : Layout H) (U : Finset (Port p n m)) (s : Site L) :=
  ∀ y, separation s y ≤ 2 → ∀ t, separation y t ≤ 1 →
    D.bridgeOn A ℓ y t (D.recordOn A ℓ y U) (D.recordOn A ℓ t U)

def qualityOn (A : Deck B N M l₀) (ℓ : Layout H) (U : Finset (Port p n m)) (s : Site L) : ℕ :=
  if D.PermitOn A ℓ U s then 1 else 0

theorem row_quality_le (A : Deck B N M l₀) (ℓ : Layout H) (U : Finset (Port p n m)) (s : Site L) :
    D.qualityOn A ℓ U s ≤ 1 := by unfold qualityOn; split <;> simp

theorem row_quality_mono (hu : U ⊆ U') (A : Deck B N M l₀) (ℓ : Layout H) (s : Site L) :
    D.qualityOn A ℓ U s ≤ D.qualityOn A ℓ U' s := by
  by_cases h : D.PermitOn A ℓ U s
  · have h' : D.PermitOn A ℓ U' s := fun y hy t ht =>
      D.row_bridge_mono (h y hy t ht) (inter_subset_inter hu (Subset.refl _)) (inter_subset_inter hu (Subset.refl _))
    simp [qualityOn,h,h']
  simp [qualityOn,h]

variable [NeZero (3*H)] {g : Garden H L} {w : Point → τ → Chime (3*H)}
  {J : Point → Prop}

theorem row_stands_local (hz : ℓ.zoned L)
    (hp : D.examined A g δ w ℓ J)
    (hx : Safe H (10*ℓ.B) (fun X => X ∈ ℓ.blocks ∧ J X) (coords (s-δ))) :
    (∃ e, D.standsOn A ℓ s (D.recordOn A ℓ s D.wire) e) ∧ Many (D.votesOn A ℓ s) := by
  have hh : Many (D.votesOn A ℓ s) := D.row_votes_many (A := A) hz hp (fun _ h => hx _ (h.mono (by omega)))
  obtain ⟨e,he⟩ := hh.member
  exact ⟨⟨e,D.votesOn A ℓ s,hh,fun e' he' => D.row_within_rep (A := A) hz hp hx he he'⟩,hh⟩

theorem row_bridge_local (hz : ℓ.zoned L)
    (hp : D.examined A g δ w ℓ J)
    (hx : Safe H (11*ℓ.B) (fun X => X ∈ ℓ.blocks ∧ J X) (coords (s-δ))) (ht : separation s t ≤ 1) :
    D.bridgeOn A ℓ s t (D.recordOn A ℓ s D.wire) (D.recordOn A ℓ t D.wire) := by
  have hh := ℓ.gap
  have hg := ℓ.speed
  have hn := separated_local ((center_pad (hz _ hx.center.1) g.side).mono (by omega)) ht
  have hs : Safe H (10*ℓ.B) (fun X => X ∈ ℓ.blocks ∧ J X) (coords (s-δ)) := fun _ h => hx _ (h.mono (by omega))
  have hy := hx.shift hn (by omega : 1 + 10*ℓ.B ≤ 11*ℓ.B)
  obtain ⟨h₁,ha⟩ := D.row_stands_local (A := A) hz hp hs
  obtain ⟨h₂,hb⟩ := D.row_stands_local (A := A) hz hp hy
  refine ⟨h₁,h₂,_,_,ha,hb,fun e he e' he' => ?_⟩
  exact (D.row_votes_rep (A := A) hz hp hs ht he he').mono (fun ω hw => subset_union_left.trans hw)
    (Subset.refl _) le_rfl

theorem row_quality_one (hz : ℓ.zoned L)
    (hp : D.examined A g δ w ℓ J)
    (hx : Safe H (12*ℓ.B) (fun X => X ∈ ℓ.blocks ∧ J X) (coords (s-δ))) :
    D.qualityOn A ℓ D.wire s = 1 := by
  apply ite_eq_left
  intro y hy t ht
  have := ℓ.gap
  have := ℓ.speed
  have hn := separated_local ((center_pad (hz _ hx.center.1) g.side).mono (by omega)) hy
  exact D.row_bridge_local (A := A) hz hp (hx.shift hn (by omega : 2 + 11*ℓ.B ≤ 12*ℓ.B)) ht

end Mott.Wind.Signal

