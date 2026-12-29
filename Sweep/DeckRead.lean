module

public import Sweep.DeckQuality

/-! # Reading the physical voltage and locating its coefficients -/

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

def decoderOn (A : Deck B N M l₀) (ℓ : Layout H) (s t : Site L)
    (U Z : Finset (Port p n m)) : B.Mark → ℝ :=
  if h : D.bridgeOn A ℓ s t U Z then (D.row_bridge_rep h).choose else 0

def coeffOn (A : Deck B N M l₀) (ℓ : Layout H) (s t : Site L)
    (U : Finset (Port p n m)) :=
  D.decoderOn A ℓ s t (D.recordOn A ℓ s U) (D.recordOn A ℓ t U)

def voltageOn (A : Deck B N M l₀) (ℓ : Layout H) (ω : Test B) (s : Site L) :=
  D.readingOn A ℓ s (D.delegateOn A ℓ s (D.recordOn A ℓ s (D.repin ω).wire)) ω

theorem row_coeff_box (A : Deck B N M l₀) (ℓ : Layout H) (s t : Site L) (U : Finset (Port p n m)) :
    Cert.Box (D.linksOn A H ℓ.B s ∪ D.linksOn A H ℓ.B t) (fixedPrice ℓ) (D.coeffOn A ℓ s t U) := by
  unfold coeffOn decoderOn
  split
  next h => exact (D.row_bridge_rep h).choose_spec.1
  exact Cert.Box.zero _ _

theorem row_reads (A : Deck B N M l₀) (ℓ : Layout H) (ω : Test B) :
    Road.Reads (D.qualityOn A ℓ) (D.coeffOn A ℓ) (D.repin ω).wire D.axis (D.currents ω)
      (D.voltageOn A ℓ ω) := by
  intro x h s hs t ht
  have hx : D.PermitOn A ℓ (D.repin ω).wire x := by
    by_contra he
    exact h (ite_eq_right he)
  have hb := hx s hs t ht
  have he := (D.row_bridge_rep hb).choose_spec.2 ω
    (show D.keeps (D.recordOn A ℓ s (D.repin ω).wire ∪ D.recordOn A ℓ t (D.repin ω).wire) ω from
      union_subset inter_subset_left inter_subset_left)
  rw [coeffOn,decoderOn,dite_eq_left hb,← he,increment,voltageOn,voltageOn,offsetOn]
  ring

omit [NeZero L] in
theorem row_links_repin (A : Deck B N M l₀) (ℓ : Layout H) (s : Site L) (ω : Test B) :
    (D.repin ω).linksOn A H ℓ.B s = D.linksOn A H ℓ.B s := rfl

theorem row_quality_repin (A : Deck B N M l₀) (ℓ : Layout H) (ω : Test B) :
    (D.repin ω).qualityOn A ℓ = D.qualityOn A ℓ := rfl

theorem coeff_supported (A : Deck B N M l₀) (ℓ : Layout H) (s t : Site L)
    (U : Finset (Port p n m)) (j : B.Mark) (hj : B.group j ≠ A.band) :
    D.coeffOn A ℓ s t U j = 0 := by
  apply (D.row_coeff_box A ℓ s t U).2
  intro hh
  rcases mem_union.mp hh with h|h <;> exact hj (D.link_slot h).1

end Mott.Wind.Signal

