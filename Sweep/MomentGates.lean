module

public import Sweep.GateRisk
public import Sweep.MomentBoard

/-! # Routed fourth moments under one simultaneous gate event -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero (3*H)] [NeZero p] [DecidableEq τ]
  (ha : B.Aligned π) (g : Garden H L) (off : Site L) (w : Fin (k+1) → Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A₀ : Fin (k+1) → Point → Prop}


open Stack Wind.Resolvent Sweep.Chain
variable {D : Calendar τ l₀ d} {c : Toss B.Mark} {l F m₀ : ℕ}


variable {a₁ a₂ : Fin p}
  {V : Toss B.Mark → Port ((k+1)*p) N M → Fin p}

variable [Fintype τ] {P : Finset (activeFilm B)} {x : activeFilm B} {o : Site L}

open Cylinder Wind.Scale Short
variable {η : ℝ} {m₁ : ℕ} {u : Cutoffs}
variable (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε)

def tileCount (ℓ : Layout H) : ℝ := ((↑((ℓ.b^(ℓ.d-ℓ.n))^3:ℕ)):ℝ)

structure RareGates (ℓ : Layout H) (ε η : ℝ) (L F : ℕ) : Prop where
  tiles : Bound ((L:ℝ)^12) (tileCount ℓ) 1
  roof : Bound ((L:ℝ)^12) (((L:ℝ)^12)^24 * (ε^3)^(2^ℓ.n)) 0
  pins : Bound ((L:ℝ)^12) (((L:ℝ)^12)^24 * Real.exp (-η*F)) 0

include ha in
theorem gate_moment (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M) (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (ht : k+1 ≤ ℓ.b^ℓ.n) (hd : Stack.roomy ℓ (k+1) M (week (k+1) N M * F))
    (hs : GateSizes ℓ k N M l J m₀ m₁ L η)
    (hy : B.lit h α g hu) (hJ : B.crowdedFilm J)
    (hg : RareGates ℓ ε η L F) (ht' : Adequate u L (gateCost ℓ k N M l J) m₁ F η)
    (hp : p = L^3) (i : Axis) :
    boardMoment B π i ≤ fourthCost L u.W ((bondSum B.slots B.z i (fun _ => 1)^2)^2)
      (bondMass B.slots B.z ^ 2) := by
  have hq : Crowded (Wind.Resolvent.place B.chart.site (activeFilm B)) (gateCost ℓ k N M l J) :=
    fun z => (hJ z).trans ((Nat.le_add_right J 3).trans (gate_large ℓ k N M l J))
  refine board_moment B ha.follows i hq ht' ?_
  have hN := crowded_card hq univ
  rw [card_univ,Fintype.card_coe] at hN
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast (NeZero.pos L : 1 ≤ L)
  have hv := Bound.one (by positivity) (pow_le_pow_right₀ hL (by decide : 3 ≤ 12))
  have hp' : Bound ((L:ℝ)^12) ((L:ℝ)^3 * (p:ℝ)^2) 1 := by
    rw [hp,Nat.cast_pow,← pow_mul,← pow_add]
    exact Bound.one (by positivity) (pow_le_pow_right₀ hL (by decide))
  have ht₀ := Bound.one (Nat.cast_nonneg _) (hN.trans ht'.size)
  exact small_product (by linarith only [ht'.large]) hv hp' hg.tiles ht₀ hg.roof hg.pins
    (openingRisk_nn _ _ _ _ _ _) (B.gate_risk h α ha g hu hcal ho hz hc hb hh ht hd hs hy hJ)

end Book
end Mott
