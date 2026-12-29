module

public import Sweep.PacketCut

/-! # Uniform spatial norm of the remainder after a finite range localization -/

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


def cutFactor (Q D : ℕ) := 3 * traceSmall Q D 1 1 * (1+3*travelFactor Q)

theorem cutFactor_nonneg (Q D : ℕ) : 0 ≤ cutFactor Q D := by
  have := small_nonneg Q D 1 1
  have ht := travel_pos Q
  unfold cutFactor
  positivity

theorem Compare.cut_vector (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hD : L ≤ 2^D) (hz : 1 ≤ z) (hl : z^32 ≤ L) (hr : Renew d K M)
    (hd : 1/2 ≤ d) (he : d < 1) :
    vectorCost s (fun i => cutError K M d (z^32-1) (q₃ i)) ≤
      cutFactor Q D / z * (Fintype.card X + vectorCost s q₃) := by
  have hv := sum_le_sum (s := univ) fun i _ => hc.cut_trace hk hs hD hz hl hr hd he i
  rw [sum_const,card_univ,show Fintype.card Axis = 3 from Fintype.card_fin 3,nsmul_eq_mul,
    Nat.cast_ofNat] at hv
  have hp := small_nonneg Q D L z
  have hq := travel_pos Q
  have hu : journey s q₃ Q ≤
      (1+3*travelFactor Q) * (Fintype.card X + vectorCost s q₃) := by
    rw [mul_add]
    exact (hs.journey hk Q).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by linarith only [hq]) (vector_nonneg _ _)))
  have hb : traceSmall Q D L z ≤ traceSmall Q D 1 1 / z :=
    (le_div_iff₀ (by positivity)).mpr (trace_gain Q D hz hl)
  have hw := mul_le_mul_of_nonneg_left hu hp
  have hh := vector_nonneg s q₃
  have hx := hw.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  refine hv.trans ((mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_)
  unfold cutFactor
  ring

end Sweep.Chain
