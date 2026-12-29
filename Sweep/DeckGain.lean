module

public import Sweep.DeckPrice
public import Sweep.ParallelGain
public import Winding.PathMesh

/-! # The long-cycle test on all time strips of one physical reel -/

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


open Probe Road Plots

variable {g₀ u₀ z₀ : ℕ} {θ ξ : ℝ} {P₀ : Fin (κ+1) → Toss B.Mark → Prop}

/-- The spatial condition is evaluated within a single row of the indicated strip. -/
def inspected (E : Weeks κ l₀ m) (b : Fin (κ+1)) (α : Stamp N M ≃ τ) (ℓ : Layout H) :=
  ∀ (ho : StripOrder B E α) (i₀ : Fin (M+1)) (hi : i₀ ≠ 0),
    Watched ℓ D.axis (D.qualityOn ⟨E,b,α,i₀,hi,ho⟩ ℓ D.wire)

theorem deck_gain (hc : Climb ℓ g₀ u₀ z₀ L) (hx : ℓ.o = fun _ => 2)
    (ho : StripOrder B E α) (hM : 0 < M) (hξ : 0 < ξ) (ht : 0 ≤ θ)
    (hp : ∀ b c, P₀ b c → (D.repin (c,D.root)).inspected E b α ℓ ∧
      6*ξ*p ≤ ((orbit (Mott.turn (B.contacts.replace c D.π)) D.root).card:ℝ)) :
    (2*θ*area ℓ ξ)*(∑ b, (fair B.Mark).law.event (P₀ b)) -
        θ^2 * (expense ℓ ξ (Plots.budget ℓ.b) * (L:ℝ)^3 * ↑(κ+1:ℕ)) ≤
      (fair B.Mark).law.eval (fun c => Value (B := B) D.axis ξ (B.contacts.replace c D.π)) := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := cost_bounds ℓ
  let l : Fin (M+1) := ⟨1,by omega⟩
  have hl : l ≠ 0 := by intro h; have := congrArg Fin.val h; simp [l] at this
  let A : Fin (κ+1) → Deck B N M l₀ := fun b => ⟨E,b,α,l,hl,ho⟩
  simp only [Value,← B.contacts.circuit_run]
  rw [show ((κ+1:ℕ):ℝ) = Fintype.card (Fin (κ+1)) by rw [Fintype.card_fin]]
  refine parallel_gain (D := D.net) (a := D.root) hc D.axis B.group
    (fun b => D.coeff_supported (A b) ℓ) (fun b => D.row_quality_rates (A b) ℓ h₁)
    h₀ (Plots.budget_nonneg _) (fun b => D.row_quality_le (A b) ℓ)
    (fun b => D.row_majorant_upper (A b) ℓ) (fun b => D.row_majorant_nn (A b) ℓ)
    (fun b s => (D.row_total (A b) ℓ s).trans h₂)
    (fun b j => (D.row_column_le (A b) ℓ j).trans h₃)
    (fun b => D.row_coeff_change (A b) ℓ) (B.contacts.built _)
    (sectionAt (0,0)) (filmD B.slots (seam D.axis) B.z)
    P₀ hξ ht (fun b y k => ⟨_,D.row_reads (A b) ℓ (y,k)⟩) ?_
  intro b y hy
  obtain ⟨hy₁,hy₂⟩ := hp b y hy
  refine ⟨?_,Watched.full hc hx (hy₁ ho l hl)⟩
  rw [uniform_size,le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos p) : (0:ℝ) < p)]
  have hh : SectionOf (D.net.run y) (Mott.turn (B.contacts.replace y D.π)) (sectionAt (0,0)) :=
    B.contacts.at_section y D.π
  rwa [section_orbit hh]

end Mott.Wind.Signal

