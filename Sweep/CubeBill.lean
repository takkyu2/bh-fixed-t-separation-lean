module

public import Sweep.CubeBase

/-! # Low modes in terms of four differences and a bond current -/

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

open Wind.Scale Spray
variable {η : ℝ} {u : Cutoffs} {H : ℕ}


def localBill (r R : ℝ) (s : X → Site L) (q₃ : Axis → X → ℝ)
    (m t : ℕ) (c : Toss ι) (P : Finset X) :=
  let B := Wind.Resolvent.mesh (D.run c) P
  let C := corePart D m B
  4 * diffPrice R m (ringFields s q₃ (D.run c) (skipped D m c P)) +
    6 * diffPrice R m (ringFields s q₃ (D.run c) (B \ C)) +
    8 * diffPrice R (t^32-1) (returnFields D r s q₃ C c (t^32-1))

omit [Fintype ι] in
theorem bill_eq (hb : D.Built) (hf : Embedded D s q₃)
    (hm : 8*m+3 ≤ L) (ht : 1 ≤ t) (hl : t^32 ≤ L)
    (r R : ℝ) (c : Toss ι) (P : Finset X) :
    packetTerms D r R s q₃ m t c P = localBill D r R s q₃ m t c P := by
  let B := Wind.Resolvent.mesh (D.run c) P
  have hc : Wind.Resolvent.mesh (D.run c) P = B := rfl
  have hp : 0 < t ^ 32 := by positivity
  have hn : t^32-1 < L := by omega
  have hi := mesh_invariant (core_isolated D hc m).2.1
  simp only [packetTerms, localBill, missed_price D hb hf hm, fringe_price D hb hf hc hm,
    return_price D hb hf hi hn, B]

theorem bill_plan (hb : D.Built) (hf : Embedded D s q₃) (hq : Crowded s Q)
    (h : Adequate u L Q m H η) (hd : η ≤ r) (hu : r ≤ 1/2)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * openingRisk D η s Q m H) 0)
    (ht : 1 ≤ t) (hl : t^32 ≤ L) (hR : 0 < R) (hL : R ≤ L) (c : Toss ι) :
    let T := uniformPins X (h.density.trans_le hd) hu
    retainedLow D T R s q₃ ≤
      8 * lowBase R s q₃ (D.run c) + 8 * diffPrice R 1 (shiftFields s q₃ (D.run c)) +
      (blend ι T).eval (fun a => localBill D r R s q₃ m t a.1 (marks a.2)) +
      packetRate Q u.J t R * packetPrice L Q m u (baseMass s q₃ (D.run c)) + 1 := by
  intro T
  obtain ⟨_,_,_,hm,_⟩ := h.usual.size
  have hh := packet_plan D hb hf hq h hd hu ho ht hl hR hL c
  simp only [packetMean, bill_eq D hb hf hm ht hl] at hh
  refine hh.trans (add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl)
  linarith only [frame_base (hf.1 c) q₃ R]

end Mott.Spatial
