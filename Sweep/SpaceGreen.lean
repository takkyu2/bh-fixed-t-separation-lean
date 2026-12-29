module

public import Sweep.SpaceCapacity
public import Sweep.ChainRadius

/-! # Directed Green estimate at any distance and every diffusive time -/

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
open Mott (separation sep_triangle sep_symm sep_self)
variable {R D : ℕ} {Y : Type} [Fintype Y] {p : Y → X} {a : Site L}

variable [DecidableEq X]

def spaceCost (Q D : ℕ) := 3080 * (Q:ℝ)^2 * lineCost Q D

theorem space_nonneg (Q D : ℕ) : 0 ≤ spaceCost Q D :=
  mul_nonneg (by positivity) (line_nonneg Q D)

theorem Compare.visit_cap (h : Compare K s b Q) (hk : Markov K) (hs : UnitRange K s)
    (hd : L ≤ 2^D) (hr : R ≤ separation (s x) (s y)) (hn : n ≤ window Q L) :
    R * visits (slow K) n x y ≤ spaceCost Q D := by
  by_cases hh : n = 0
  · rw [hh,visits,range_zero,sum_empty,mul_zero]
    exact space_nonneg Q D
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hh)
  have hq : (1:ℝ) ≤ (Q:ℝ)^2 := one_le_pow₀ (by exact_mod_cast h.1)
  have hl := side_pos L
  rw [window_eq] at hn
  have hv : (n:ℝ) ≤ 768*(Q:ℝ)^2 * (L:ℝ)^2 := by exact_mod_cast hn
  have he : (1/(L:ℝ))^2 * ((2*n:ℕ):ℝ) + 4 ≤ 1540 * (Q:ℝ)^2 := by
    push_cast
    rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul]
    apply le_sub_iff_add_le.mp
    rw [div_le_iff₀ (by positivity)]
    linarith only [hv,mul_le_mul_of_nonneg_right hq (sq_nonneg (L:ℝ))]
  have ht := (mul_le_mul_of_nonneg_left (hk.slow_markov.cone_bounds n y x).1
    (Nat.cast_nonneg R)).trans (h.cone_cap hk hs hd hr (2*n))
  have hu := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (line_nonneg Q D)) (Nat.cast_nonneg _))
  push_cast at hu
  apply le_of_mul_le_mul_right _ hp
  unfold spaceCost
  linarith only [hu]

theorem Compare.off_diag (h : Compare K s b Q) (hk : Markov K) (hs : UnitRange K s)
    (hd : L ≤ 2^D) (hr : R ≤ separation (s x) (s y)) (hp : 0 < R)
    (hn : n ≤ window Q L) : ∑ j ∈ range n, (slow K ^ j) x y ≤ spaceCost Q D / R := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h.visit_cap hk hs hd hr hn

end Sweep.Chain
