module

public import Sweep.RidgeGain

/-! # Uniform spatial drift estimate on every finite compared chain -/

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

theorem Compare.vector_trace (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hD : L ≤ 2^D) (hz : 1 ≤ z) (hl : z^32 ≤ L) (hr : Renew d K M)
    (hd : 1/2 ≤ d) (he : d < 1) :
    vectorCost s (fun i => difference M d (q₃ i)) ≤
      background Q D z * (L:ℝ)^3 + Chain.coefficient Q D / z * vectorCost s q₃ := by
  have hv := sum_le_sum (s := univ) fun i _ => hc.spatial_trace hk hs hD hz hl hr hd he i
  rw [sum_const,card_univ,show Fintype.card Axis = 3 from Fintype.card_fin 3,nsmul_eq_mul,
    Nat.cast_ofNat] at hv
  have hp := small_nonneg Q D L z
  have hq := travel_pos Q
  have hu := hs.journey hk Q
  have ha := trace_gain Q D hz hl
  have ht : traceSmall Q D L z ≤ traceSmall Q D 1 1 :=
    (le_mul_of_one_le_right hp (by exact_mod_cast hz : (1:ℝ) ≤ z)).trans ha
  have hb : traceSmall Q D L z ≤ traceSmall Q D 1 1 / z :=
    (le_div_iff₀ (by positivity)).mpr ha
  have hw := hu.trans (add_le_add (mul_le_mul_of_nonneg_left hc.count (by positivity)) le_rfl)
  have hj := (mul_le_mul_of_nonneg_left hw hp)
  rw [mul_add] at hj
  have hx := hj.trans (add_le_add
    (mul_le_mul_of_nonneg_right ht (by positivity))
    (mul_le_mul_of_nonneg_right hb (mul_nonneg hq (vector_nonneg _ _))))
  refine hv.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hx)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_)
  unfold background Chain.coefficient traceBase
  push_cast
  ring

end Sweep.Chain
