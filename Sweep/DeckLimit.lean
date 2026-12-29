module

public import Sweep.DeckSpool

/-! # A macroscopic winding moment linear in the number of strips -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M κ l₀ : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
  {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book (Fin (κ+1) × τ) L K n m p d} {j : B.Mark} {b : Fin (κ+1)}
  {v v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

open Signal Recorder

variable {g₀ u₀ z₀ : ℕ} {θ ξ γ r₀ h₀ w₀ s₀ : ℝ}

omit [NeZero K] [NeZero p] in
theorem dense_limit (hξ : 0 < ξ) (hγ : 0 < γ) (T : MeshSize s₀ r₀ w₀ m) (hL : 3 ≤ L) (i : Axis)
    (ho : ℓ.o = fun _ => 2)
    (hc : Climb ℓ g₀ u₀ z₀ L) (hM : 0 < M)
    (E : Weeks κ l₀ m) (cal : Calendar τ l₀ d) (α : Stamp N M ≃ τ)
    (ht : StrictMono (fun i => cal.layer (α (finProdFinEquiv.symm i))))
    (hb : ∀ᶠ n : ℕ in atTop, ∀ h : ℝ,
      ∀ P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r₀) h (w₀/((n+1:ℕ):ℝ)),
      P.Projected (L^3) (price L) →
      ∃ hk : 2 ≤ L^3, ∀ b' j,
        γ/2 ≤ Book.meshDense E b' α ξ cal hk hL le_rfl P ℓ j) :
    ↑(κ+1:ℕ) * macroGain ℓ ξ γ (Plots.budget ℓ.b) ≤
      exactMean squares (sizeCut (L^3) (ξ/3)) L r₀ (beta s₀ r₀) i / L := by
  have hw : 0 ≤ w₀ := by linarith only [T.lower]
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hl,T.length]
  refine ge_of_tendsto (Recorder.mesh_limit squares _ hL le_rfl m 0 T.pos.le hw i) ?_
  filter_upwards [hb] with n hn
  obtain ⟨h,P,hp⟩ := project_uniform T hL n
  obtain ⟨hk,ha⟩ := hn h P hp
  let J := Plots.budget ℓ.b
  have he := expense_pos ℓ (show 0 < ξ/3 by positivity) (Plots.budget_nonneg ℓ.b)
  have hx := macroYield_pos ℓ hξ hγ
  let t := macroYield ℓ ξ γ / (expense ℓ (ξ/3) J * L)
  have ht' : 0 ≤ t := by unfold t J; positivity
  refine le_trans ?_ (dense_mesh hc ho hξ ht' E cal hM ht hk hL le_rfl P T.pos.le hw i)
  have hm := sum_le_sum (s := univ) (fun b _ => macroYield_le hc hξ hγ (ha b i))
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_sum] at hm
  rw [mul_assoc (2*t)]
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hm (by positivity)) le_rfl)
  exact le_of_eq (by unfold macroGain t J; field_simp; ring)

end Mott.Wind

