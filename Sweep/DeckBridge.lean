module

public import Sweep.DeckCross

/-! # Monotone majority decisions and common linear coefficients -/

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

def standsOn (A : Deck B N M l₀) (ℓ : Layout H) (s : Site L)
    (U : Finset (Port p n m)) (e : Samples ℓ) :=
  ∃ J, Many J ∧ ∀ e' ∈ J, Cert.Rep (D.keeps U) D.currents (D.linksOn A H ℓ.B s)
    (fare ℓ) (D.readingOn A ℓ s e) (D.readingOn A ℓ s e')

def delegateOn (A : Deck B N M l₀) (ℓ : Layout H) (s : Site L) (U : Finset (Port p n m)) : Samples ℓ :=
  if h : ∃ e, D.standsOn A ℓ s U e then h.choose else 0

def bridgeOn (A : Deck B N M l₀) (ℓ : Layout H) (s t : Site L)
    (U Z : Finset (Port p n m)) :=
  (∃ e, D.standsOn A ℓ s U e) ∧ (∃ e', D.standsOn A ℓ t Z e') ∧
  ∃ J₁ J₂, Many J₁ ∧ Many J₂ ∧ ∀ e ∈ J₁, ∀ e' ∈ J₂,
    Cert.Rep (D.keeps (U ∪ Z)) D.currents (D.linksOn A H ℓ.B s)
      (fare ℓ) (D.offsetOn A ℓ s t e) (D.readingOn A ℓ t e')

theorem row_delegate_ok (h : ∃ e, D.standsOn A ℓ s U e) : D.standsOn A ℓ s U (D.delegateOn A ℓ s U) := by
  rw [delegateOn,dite_eq_left h]
  exact h.choose_spec

theorem row_stands_mono (h : D.standsOn A ℓ s U e) (hu : U ⊆ U') : D.standsOn A ℓ s U' e := by
  obtain ⟨J,ha,he⟩ := h
  exact ⟨J,ha,fun e' he' => (he e' he').mono (fun ω hw => hu.trans hw) (Subset.refl _) le_rfl⟩

theorem row_bridge_mono (h : D.bridgeOn A ℓ s t U Z) (hu : U ⊆ U') (hz : Z ⊆ Z') :
    D.bridgeOn A ℓ s t U' Z' := by
  obtain ⟨⟨e₁,h₁⟩,⟨e₂,h₂⟩,J₁,J₂,ha,hb,he⟩ := h
  exact ⟨⟨e₁,D.row_stands_mono h₁ hu⟩,⟨e₂,D.row_stands_mono h₂ hz⟩,J₁,J₂,ha,hb,
    fun e hx e' hy => (he e hx e' hy).mono (fun ω hw => (union_subset_union hu hz).trans hw)
      (Subset.refl _) le_rfl⟩

theorem row_bridge_rep (h : D.bridgeOn A ℓ s t U Z) :
    Cert.Rep (D.keeps (U ∪ Z)) D.currents (D.linksOn A H ℓ.B s ∪ D.linksOn A H ℓ.B t)
      (fixedPrice ℓ) (D.offsetOn A ℓ s t (D.delegateOn A ℓ s U))
      (D.readingOn A ℓ t (D.delegateOn A ℓ t Z)) := by
  obtain ⟨h₁,h₂,J₁,J₂,ha,hb,hc⟩ := h
  obtain ⟨J,hh,hx⟩ := D.row_delegate_ok h₁
  obtain ⟨B',hh',hy⟩ := D.row_delegate_ok h₂
  obtain ⟨e,he,he'⟩ := hh.share ha
  obtain ⟨f,hf,hf'⟩ := hh'.share hb
  have hur (ω) (hw : D.keeps (U ∪ Z) ω) : D.keeps U ω := subset_union_left.trans hw
  have hzr (ω) (hw : D.keeps (U ∪ Z) ω) : D.keeps Z ω := subset_union_right.trans hw
  have hs : Cert.Rep (D.keeps (U ∪ Z)) D.currents (D.linksOn A H ℓ.B s)
      (fare ℓ) (D.offsetOn A ℓ s t (D.delegateOn A ℓ s U)) (D.offsetOn A ℓ s t e) :=
    ((hx e he).mono hur (Subset.refl _) le_rfl).rewrite fun ω _ => by simp [offsetOn]
  have hm := hs.trans (hc e he' f hf')
  have ht := (hy f hf).symm.mono hzr (K := D.linksOn A H ℓ.B s ∪ D.linksOn A H ℓ.B t)
      subset_union_right le_rfl
  exact ((hm.mono (fun _ => id) subset_union_left le_rfl).trans ht).bound (by unfold fixedPrice; omega)

end Mott.Wind.Signal

