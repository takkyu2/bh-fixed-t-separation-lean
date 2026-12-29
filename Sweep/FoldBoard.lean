module

public import Sweep.FoldRough
public import Sweep.SlotGates

/-! # Evaluating both marked energies on the aligned switch boards -/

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


open Wind
variable {H₀ : ℕ} {r₀ : ℝ}

def onBoard (π : Reel p n m) (i : Axis) :=
  (L:ℝ)^2 * (fair B.Mark).law.eval (fun c =>
    self (filmD B.slots (seam i) B.z) ((B.contacts.circuit π).run c))

def markedBoard (hr : 0 < r₀) (hs : r₀ ≤ 1/2) (π : Reel p n m) (i : Axis) (b : Option Bool) :=
  Window.marked (smallCircuit B π) (uniformPins _ hr hs)
    (currents (disp B) (activeFilm B) i) b

omit [NeZero L] [NeZero (3*H)] in
theorem onBoard_eq (hf : B.chart.Follows π) (i : Axis) :
    B.onBoard π i = (fair B.Mark).law.eval (fun c =>
      self (currents (disp B) (activeFilm B) i) ((smallCircuit B π).run c)) := by
  rw [onBoard,← Weighted.eval_mul]
  refine Weighted.eval_congr _ fun c _ => ?_
  change _ = self (datum (activeFilm B) (disp B i))
    (reduced ((B.contacts.circuit π).run c) (activeFilm B))
  rw [reduced_self _ (off_disp B i),Contacts.circuit_run,self_disp B (B.contacts.change_follows c hf)]

omit [NeZero L] [NeZero (3*H)] in
theorem onBoard_loss (hf : B.chart.Follows π) (hr : 0 < r₀) (hs : r₀ ≤ 1/2)
    (i : Axis) (b : Option Bool) :
    |Window.multiplier b*B.onBoard π i - B.markedBoard hr hs π i b| ≤ 3*(#(activeFilm B):ℝ)^4 := by
  rw [onBoard_eq B hf]
  simpa only [Fintype.card_coe,markedBoard] using Window.marked_loss (smallCircuit B π) _ (covers_all _ hr hs)
    (q := currents (disp B) (activeFilm B) i)
    (fun z => ((active_embedding B hf).2 i (fun _ => false) z).1) b

set_option maxHeartbeats 700000 in
include ha in
theorem gate_factor (hcal : B.cal = h.book D)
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
    (i : Axis) (b : Option Bool) :
    |Window.multiplier b*B.onBoard π i - B.markedBoard hwin.pins_pos hwin.pins_small π i b| ≤
      Window.remainder L (gateCost ℓ k N M l J) m₁ H₀ u (bondSum B.slots B.z i (fun _ => 1)^2)
        ((bondSum B.slots B.z i (fun _ => 1)^2)^2) (bondMass B.slots B.z)
        (bondMass B.slots B.z ^ 2) := by
  have hq : Crowded B.placed (gateCost ℓ k N M l J) :=
    fun z => (hJ z).trans ((Nat.le_add_right J 3).trans (gate_large ℓ k N M l J))
  have hv := B.cover_bound h α ha g hu hcal ho hz hc hb hh ht hd hs hy hJ hg ht' hp
  have hm := hwin.both (smallCircuit B π)
    (compressed_built (B.contacts.circuit π) (B.contacts.built _) (active_contacts B π))
    (active_embedding B ha.follows) hq ht' htime hF hr hv i (fun _ => false) b
  dsimp only at hm
  rw [bond_const,bond_mass B ha.follows] at hm
  rw [onBoard_eq B ha.follows]
  exact hm

end Book
end Mott
