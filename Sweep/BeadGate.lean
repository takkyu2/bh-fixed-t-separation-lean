module

public import Sweep.BeadBoard

/-! # The marked comparison on regular boards and the crude bound on all other boards -/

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
variable {H₀ : ℕ} {r₀ : ℝ}

variable {t β : ℝ}


omit [NeZero L] [NeZero (3*H)] in
theorem bead_rough (hf : B.chart.Follows π) (hr : 0 < r₀) (hs : r₀ ≤ 1/2)
    (i : Axis) (ht₀ : t ∈ Set.Icc (0:ℝ) 1) (hβ : |β| ≤ 1) (e : ℕ) :
    B.beadBoard hr hs π i t β e -
      (fair B.Mark).law.eval (fun c => beadRead L e t β (filmD B.slots (seam i) B.z)
        (B.contacts.replace c π)) ≤ 3*(#(activeFilm B):ℝ)^4 := by
  rw [B.bead_initial hf]
  simpa only [Fintype.card_coe,beadBoard] using Bead.cost_cap (smallCircuit B π)
    (uniformPins _ hr hs) (rowLabel B) (q := currents (disp B) (activeFilm B) i)
    (fun z => ((active_embedding B hf).2 i (fun _ => false) z).1) ht₀ hβ
    (fun c => Mott.turn (B.contacts.replace c π)) e (L^2) (L^3/Nat.log 2 L)

set_option maxHeartbeats 700000 in
include ha in
theorem bead_gate (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M) (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (ht : k+1 ≤ ℓ.b^ℓ.n) (hd : Stack.roomy ℓ (k+1) M (week (k+1) N M * F))
    (hs : GateSizes ℓ k N M l J m₀ m₁ L η)
    (hy : B.lit h α g hu) (hJ : B.crowdedFilm J)
    (hg : RareGates ℓ ε η L F) (ht' : Adequate u L (gateCost ℓ k N M l J) m₁ F η)
    (hp : p = L^3)
    (hwin : Window.Range L H₀ (gateCost ℓ k N M l J) m₁)
    (htime : u.N ≤ u.n) (hF : F ≤ L^3) (hr : η ≤ Window.coarse L H₀)
    (hz₀ : 4096 ≤ Nat.log 2 L) (hz₁ : (Nat.log 2 L)^2 ≤ H₀)
    (i : Axis) (t : ℝ) (hβ : |β| ≤ 1) (e : ℕ) :
    B.beadBoard hwin.pins_pos hwin.pins_small π i t β e -
      (fair B.Mark).law.eval (fun c => beadRead L e t β (filmD B.slots (seam i) B.z)
        (B.contacts.replace c π)) ≤
      Bead.margin L e (Window.remainder L (gateCost ℓ k N M l J) m₁ H₀ u (bondSum B.slots B.z i (fun _ => 1)^2)
        ((bondSum B.slots B.z i (fun _ => 1)^2)^2) (bondMass B.slots B.z)
        (bondMass B.slots B.z ^ 2)) := by
  have hq : Crowded B.placed (gateCost ℓ k N M l J) :=
    fun z => (hJ z).trans ((Nat.le_add_right J 3).trans (gate_large ℓ k N M l J))
  have hv := B.cover_bound h α ha g hu hcal ho hz hc hb hh ht hd hs hy hJ hg ht' hp
  have hm := Bead.joint (smallCircuit B π) hwin hz₀ hz₁
    (compressed_built (B.contacts.circuit π) (B.contacts.built _) (active_contacts B π))
    (active_embedding B ha.follows) hq ht' htime hF hr hv (rowLabel B) hp
    (fun c => Mott.turn (B.contacts.replace c π)) (B.bead_section π) t hβ e i (fun _ => false)
  dsimp only at hm
  rw [bond_const,bond_mass B ha.follows] at hm
  rw [B.bead_initial ha.follows]
  exact hm

end Book

end Mott
