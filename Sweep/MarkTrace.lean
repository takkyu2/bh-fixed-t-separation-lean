module

public import Sweep.MarkFilm

/-! # Universal trace drift for retained physical lattice circuits -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


open Sweep.Chain

variable {L Q : ℕ} {r : ℝ}

variable {s : α → Site L} {q₃ : Axis → α → ℝ} {J t : ℕ}

open Spray

variable (S : Spray α)

def tiltVector (r : ℝ) (B : Finset α) (q₃ : Axis → α → ℝ) (i : Axis) (z : α) :=
  q₃ i z * (biasIn D S B (source z) z - principal S r B)

def chargeMass (s : α → Site L) (q₃ : Axis → α → ℝ) (B : Finset α) :=
  vectorCost (place s B) (currents q₃ B)

theorem tilt_eq (hs : Covers D S) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (q₃ : Axis → α → ℝ) :
    currents (tiltVector D S r B q₃) B =
      fun i => Sweep.Chain.difference (renewalMatrix D S B) (1-r) (currents q₃ B i) := by
  funext i z
  rw [Sweep.Chain.difference,live_principal S hr,renewalMatrix,Matrix.of_apply,
    leaving_eq D S (portion_pos D S hs hc) _ z.property,source,ite_eq_left rfl]
  simp only [currents,datum,tiltVector]
  ring

theorem live_spatial [NeZero L] (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) {b : Site L → B} (hg : Compare (live D B c) (place s B) b Q)
    (hJ : L ≤ 2^J) (ht : 1 ≤ t) (hl : t^32 ≤ L) :
    chargeMass s (tiltVector D S r B q₃) B ≤
      background Q J t * (L:ℝ)^3 + coefficient Q J / t * chargeMass s q₃ B := by
  rw [chargeMass,tilt_eq D S hs hc hr]
  exact hg.vector_trace (live_markov D hb hc) (live_cubic D hf B c) hJ ht hl
    (renewal_matrix D S hs hb hc hr) (by linarith) (by linarith)

theorem chart_spatial [NeZero L] (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) {b : Site L → B}
    (hg : Sweep.Chain.Chart (live D B c) (place s B) b Q)
    (hJ : L ≤ 2^J) (ht : 1 ≤ t) (hl : t^32 ≤ L) :
    chargeMass s (tiltVector D S r B q₃) B ≤
      background (2*Q^3) J t * (L:ℝ)^3 + coefficient (2*Q^3) J / t * chargeMass s q₃ B :=
  live_spatial D S hs hb hc hr hp hu hf (hg.compare (live_markov D hb hc)) hJ ht hl

end Mott.Wind.Resolvent
