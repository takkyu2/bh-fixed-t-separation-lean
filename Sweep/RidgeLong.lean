module

public import Sweep.RidgeRemainder

/-! # The long-time spatial remainder gains an inverse box length -/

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

open Bose

theorem all_low (L : ℕ) [NeZero L] : low L (1/4) = univ := by
  refine eq_univ_of_forall fun k => mem_filter.mpr ⟨mem_univ _,?_⟩
  have he (i : Axis) : 2 * (1 - Real.cos (angle (k i))) ≤ 4 := by
    linarith only [Real.neg_one_le_cos (angle (k i))]
  have ht : gap k ≤ 12 := (sum_le_sum fun i _ => he i).trans (by norm_num [Axis])
  have hu : (1/(L:ℝ))^2 ≤ 1 := pow_le_one₀ (by positivity)
    ((div_le_one (side_pos L)).mpr (by exact_mod_cast NeZero.one_le))
  unfold delta
  linarith only [ht,hu]

theorem Compare.spatial_long (hc : Compare K s b Q) (hk : Markov K)
    (hr : Renew d K M) (hd : 1/2 ≤ d) (he : d < 1) (q : X → ℝ) :
    normCost s (remainder K M d Q L q) ≤ 128032 * traceCost Q L * budget s (fun x => q x) := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have ht := hc.long_low hk hr hd he (fun x => q x)
    (by norm_num : (0:ℝ) < 1/4) (by linarith only [hl])
  rw [all_low] at ht
  rw [normCost,Current.neg]
  simp_rw [long_fourier]
  rw [div_le_iff₀ (Nat.cast_pos.mpr (pow_pos (NeZero.pos L) 3))]
  exact ht.trans_eq (by ring)

end Sweep.Chain
