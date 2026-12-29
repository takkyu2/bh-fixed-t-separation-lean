module

public import Sweep.RidgeDrift

/-! # Isolating the exact finite range part of the diagonal return trace -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self ringSep ringSep_triangle)
variable {R D t l r : ℕ} {i : Axis} {q : X → ℝ} {v₀ : Site L → ℝ}

variable [DecidableEq X]

variable {q₃ : Axis → X → ℝ} {S : Finset ℕ} {z : ℕ} {d : ℝ} {M : Matrix X X ℝ}


def cutPacket (K : Matrix X X ℝ) (d : ℝ) (n : ℕ) (q : X → ℝ) :=
  packet K q (range n) (stages d)

def cutError (K M : Matrix X X ℝ) (d : ℝ) (n : ℕ) (q : X → ℝ) :=
  difference M d q - cutPacket K d n q

omit [NeZero L] [DecidableEq X] in
theorem Compare.cut_window (hc : Compare K s b Q) (hl : z^32 ≤ L) :
    ((range (window Q L)).filter fun j => j+1 < z^32) = range (z^32-1) := by
  have hw : L ≤ window Q L := by
    rw [window_eq]
    have h := hc.1
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) L).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  ext j
  simp only [mem_filter,mem_range]
  omega

theorem Compare.cut_trace (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hD : L ≤ 2^D) (hz : 1 ≤ z) (hl : z^32 ≤ L) (hr : Renew d K M)
    (hd : 1/2 ≤ d) (he : d < 1) (i : Axis) :
    normCost s (cutError K M d (z^32-1) (q₃ i)) ≤
      traceSmall Q D L z * journey s q₃ Q := by
  let T := (range (window Q L)).filter fun j => ¬j+1 < z^32
  have hh := hc.spatial hk hs hD hz (S := T)
    (fun _ hj => ⟨le_of_not_gt (mem_filter.mp hj).2,mem_range.mp (mem_filter.mp hj).1⟩)
    (fun j _ => stages_abs hd he j) i
  have ht := (hc.spatial_long hk hr hd he (q₃ i)).trans (mul_le_mul_of_nonneg_left
    (hc.axis_budget q₃ i) (by unfold traceCost; positivity))
  have hq := norm_join s (remainder K M d Q L (q₃ i)) (packet K (q₃ i) T (stages d))
  have heq : remainder K M d Q L (q₃ i) + packet K (q₃ i) T (stages d) =
      cutError K M d (z^32-1) (q₃ i) := by
    rw [remainder,packet_split K _ (range _) _ (z^32),hc.cut_window hl,
      ← sub_sub,sub_add_cancel]
    rfl
  rw [heq] at hq
  have hp : 0 ≤ balance Q D z * journey s q₃ Q := by
    exact (norm_pos _ _).trans hh
  unfold traceSmall
  linarith only [hq,ht,hh,hp]

end Sweep.Chain
