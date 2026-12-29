module

public import Sweep.RidgeLong

/-! # The full short-time spatial packet with a freely tunable cutoff -/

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

theorem stages_abs (hd : 1/2 ≤ d) (he : d < 1) (j : ℕ) : |stages d j| ≤ 1 := by
  rw [stages,abs_of_nonneg (pow_nonneg (rate_mem hd he).1 _)]
  exact (rate_bound hd he _).2

theorem Compare.spatial_short (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hD : L ≤ 2^D) (hz : 1 ≤ z) (hl : z^32 ≤ L)
    (hd : 1/2 ≤ d) (he : d < 1) (i : Axis) :
    normCost s (packet K (q₃ i) (range (window Q L)) (stages d)) ≤
      2*(immediate Q D (z^32) * Fintype.card X) + 2*(balance Q D z * journey s q₃ Q) := by
  rw [packet_split _ _ _ _ (z^32)]
  refine (norm_join _ _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hc.early hk hs hD (one_le_pow₀ hz) hl
      (fun _ hj => (mem_filter.mp hj).2) (fun j _ => stages_abs hd he j) i) zero_le_two)
    (mul_le_mul_of_nonneg_left (hc.spatial hk hs hD hz ?_ (fun j _ => stages_abs hd he j) i)
      zero_le_two))
  exact fun _ hj => ⟨le_of_not_gt (mem_filter.mp hj).2,mem_range.mp (mem_filter.mp hj).1⟩

omit [DecidableEq X] in
theorem Compare.axis_budget (hc : Compare K s b Q) (q₃ : Axis → X → ℝ) (i : Axis) :
    budget s (fun x => q₃ i x) ≤ journey s q₃ Q := by
  have ht := single_le_sum (f := fun j => allowance s (q₃ j) Q)
    (fun _ _ => allow_nonneg _ _ _) (mem_univ i)
  have he : budget s (fun x => q₃ i x) ≤ allowance s (q₃ i) Q :=
    le_mul_of_one_le_left (budget_pos _ _) (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ (by exact_mod_cast hc.1)))
  unfold journey
  linarith only [ht,he,allow_nonneg s (q₃ i) Q,Nat.cast_nonneg (α := ℝ) (Fintype.card X)]

end Sweep.Chain
