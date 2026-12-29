module

public import Sweep.RingRadius
public import Sweep.RingField
public import Sweep.PacketNeutral
public import Sweep.PacketPlan

/-! # Identifying each of the three local terms of the marked account -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] {x y k : Site L} {R : ℝ}
open Tags
variable {n : ℕ} {F : Site L → Site L → ℝ} {A : (Site L → ℝ) → ℝ}

open Sweep.Chain
variable {X : Type} [Fintype X] {s : X → Site L} {q : X → ℝ} {Q : ℕ}

open Wind Wind.Resolvent
variable {f : Perm X} {B P : Finset X} {z w : X}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι X)
  {c : Toss ι} {q₃ : Axis → X → ℝ}

variable {m t : ℕ} {r : ℝ}

def diffPrice (R : ℝ) (n : ℕ) (G : Axis → Site L → Site L → ℝ) :=
  ∑ i, lowPrice R (amplitude (tests n (G i)))

def ringFields (s : X → Site L) (q₃ : Axis → X → ℝ) (f : Perm X) (B : Finset X) :=
  fun i => ringField s f (q₃ i) B

def returnFields (r : ℝ) (s : X → Site L) (q₃ : Axis → X → ℝ)
    (B : Finset X) (c : Toss ι) (n : ℕ) :=
  fun i => hitField (live D B c) (Resolvent.place s B) (datum B (q₃ i)) (1-r) n

omit [Fintype ι] in
theorem missed_price (hb : D.Built) (hf : Embedded D s q₃)
    (hl : 8*m+3 ≤ L) (c : Toss ι) (P : Finset X) (R : ℝ) :
    partialMass R s q₃ (skipped D m c P) =
      diffPrice R m (ringFields s q₃ (D.run c) (skipped D m c P)) := by
  rw [action_price]
  exact sum_congr rfl fun i _ => congrArg (fun G => lowPrice R (amplitude G))
    (ring_tests (skipped_closed D m c P) (primitive_skipped D hb hf hl i c P)
      (fun _ hz _ hw => skipped_radius D hb hf hz hw))

omit [Fintype ι] in
theorem fringe_price (hb : D.Built) (hf : Embedded D s q₃)
    (hc : Wind.Resolvent.mesh (D.run c) P = B) (hl : 8*m+3 ≤ L) (R : ℝ) :
    partialMass R s q₃ (B \ corePart D m B) =
      diffPrice R m (ringFields s q₃ (D.run c) (B \ corePart D m B)) := by
  have hi := mesh_invariant (isolated_rest D hc (core_isolated D hc m)).2.1
  rw [action_price]
  exact sum_congr rfl fun i _ => congrArg (fun G => lowPrice R (amplitude G))
    (ring_tests hi (primitive_outside D hb hc hf hl i)
      (fun _ hz _ hw => excluded_radius D hb hf hc hz hw))

omit [Fintype ι] in
theorem return_price (hb : D.Built) (hf : Embedded D s q₃)
    (hc : Wind.Resolvent.mesh (D.run c) P = B)
    (hn : n < L) (r R : ℝ) :
    partialMass R s (localPacket D r B c n q₃) B =
      diffPrice R n (returnFields D r s q₃ B c n) := by
  have hh := live_cubic D hf B c
  rw [action_price]
  refine sum_congr rfl fun i _ => congrArg (fun G => lowPrice R (amplitude G)) ?_
  have he : datum B (localPacket D r B c n q₃ i) =
      cutPacket (live D B c) (1-r) n (currents q₃ B i) := by
    funext z
    simp only [datum,localPacket,dite_eq_left z.property]
  rw [he]
  exact hit_tests (live_markov D hb hc) hh.1 (hh.2 i) hn _

end Mott.Spatial
