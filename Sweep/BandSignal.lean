module

public import Sweep.BandMix

/-! # Finite-band estimates averaged over the pins and fair exchanges -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain Patch Tags
open Wind.Scale Spray
variable {L a j : ℕ} [NeZero L] {η r R : ℝ}
  {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
  {s : X → Site L} {g : Axis → X → ℝ} {D : Switches ι X}
namespace Bands
variable {A : Bands} {F : ℕ} {Y : Type}
variable (h : A.Fits L)


def signal (D : Switches ι X) (s : X → Site L) (g : Axis → X → ℝ)
    (b : LocalTerm) :=
  (blend ι (uniformPins X h.small h.upper)).eval (fun z => diffPrice A.R (A.lengthAt b)
    (b.field D s g A.m A.k A.r z.1 (marks z.2)))

def allowance (A : Bands) (D : Switches ι X) (s : X → Site L) (g : Axis → X → ℝ)
    (b : LocalTerm) (i : Axis) (o : Site L) :=
  2 * b.meanBand D s g A.m A.k A.long A.r A.R i o +
    2 * ((L^3:ℕ):ℝ) * A.fine L

theorem signal_le (hd : D.Built) (hf : Embedded D s g) (hs : Crowded s A.Q)
    (hr : η ≤ A.r)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * openingRisk D η s A.Q A.m F) 0)
    (b : LocalTerm) :
    signal h D s g b ≤ gather (A.lengthAt b) (A.allowance D s g b) := by
  let W := blend ι (uniformPins X h.small h.upper)
  have hh := W.eval_mono fun z _ => gather_diff A.R (A.lengthAt b)
    (b.field D s g A.m A.k A.r z.1 (marks z.2))
  rw [gather_eval] at hh
  refine hh.trans (gather_mono fun i o _ => ?_)
  exact (b.band (k := A.k) hd hf hs h.period h.step h.window_le h.period_le h.small h.upper
    h.reach_le F i o A.R).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (fine_bound hr ho) (by positivity)))

theorem mix_eq (D : Switches ι X) (s : X → Site L) (g : Axis → X → ℝ) :
    mix (signal h D s g) =
      (blend ι (uniformPins X h.small h.upper)).eval fun z =>
        8 * diffPrice A.R 1 (shiftFields s g (D.run z.1)) +
          localBill D A.r A.R s g A.m A.t z.1 (marks z.2) := by
  simp only [localBill,Weighted.eval_add,Weighted.eval_mul,mix,signal]
  rfl

end Bands

end Mott.Spatial
