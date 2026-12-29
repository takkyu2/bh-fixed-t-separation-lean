module

public import Sweep.SlotBoard

/-! # The short-cycle error bound on every populated board -/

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


open Wind Wind.Recorder
variable {ρ r₀ : ℝ} {H₀ : ℕ}


set_option maxHeartbeats 700000 in
include ha in
theorem gate_below (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M) (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (ht : k+1 ≤ ℓ.b^ℓ.n) (hd : Stack.roomy ℓ (k+1) M (week (k+1) N M * F))
    (hs : GateSizes ℓ k N M l J m₀ m₁ L η)
    (hy : B.lit h α g hu) (hJ : B.crowdedFilm J)
    (hg : RareGates ℓ ε η L F) (ht' : Adequate u L (gateCost ℓ k N M l J) m₁ F η)
    (hp : p = L^3)
    (hgap : GapSize u L m₁ F H₀ η r₀) (hcut : ρ*(L:ℝ)^3*m₁*r₀ ≤ 1/2) (i : Axis) :
    B.boardBelow ρ π i ≤
      2 * lowCost L H₀ u.W (bondSum B.slots B.z i (fun _ => 1)^2) (bondMass B.slots B.z) := by
  have hc' := B.lit_bands h α ha g hu hcal ho hz hc hb hh ht hd hs hy hg ht'
  have hq : Crowded B.placed (gateCost ℓ k N M l J) :=
    fun z => (hJ z).trans ((Nat.le_add_right J 3).trans (gate_large ℓ k N M l J))
  have hv := compared_opening _ (B.cover_bound h α ha g hu hcal ho hz hc hb hh ht hd hs
    hy hJ hg ht' hp)
  have hm := missed_plan (smallCircuit B π)
    (compressed_built (B.contacts.circuit π) (B.contacts.built _) (active_contacts B π))
    (active_embedding B ha.follows) hq ht' hgap hv i (fun _ => false)
  rw [bond_const,bond_mass B ha.follows] at hm
  refine (B.below_missed h α ha hcal hs hc' hJ (ht'.density.trans_le hgap.order)
    hgap.small ?_ i).trans (mul_le_mul_of_nonneg_left hm zero_le_two)
  rwa [hp,Nat.cast_pow]

end Book
end Mott
