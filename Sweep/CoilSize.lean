module

public import Sweep.CoilSum

/-! # Choice of a macroscopic excursion radius and explicit polynomial constants -/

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

variable {h H N k : ℕ} {F G W : X → X → ℝ → ℝ} {a e : ℝ}

def spanFactor (N : ℕ) := 4*(N+8)
def coilPrice (Q D N : ℕ) :=
  18 * (N+1:ℝ)^2 * spaceCost Q D * (spanFactor N:ℝ)^3

theorem coilPrice_pos (Q D N : ℕ) : 0 ≤ coilPrice Q D N := by
  have := space_nonneg Q D
  unfold coilPrice
  positivity

omit [NeZero L] in
theorem radius_choice (hl : spanFactor N ≤ L) :
    ∃ R : ℕ, 0 < R ∧ 16*R ≤ L ∧ 2*(N+1)*R ≤ L ∧ L ≤ spanFactor N * R := by
  unfold spanFactor at *
  let W := 2*(N+8)
  have hw : 1 ≤ W := by unfold W; omega
  have hh : 2*W ≤ L := by unfold W; omega
  let R := L / W
  have hr : 1 ≤ R := (Nat.le_div_iff_mul_le hw).mpr (by omega)
  have hp : W * R ≤ L := Nat.mul_div_le _ _
  refine ⟨R,hr,(Nat.mul_le_mul_right R (show 16 ≤ W by unfold W; omega)).trans hp,
    (Nat.mul_le_mul_right R (show 2*(N+1) ≤ W by unfold W; omega)).trans hp,?_⟩
  have ht : L < (R+1)*W := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)
  have he : W ≤ W*R := le_mul_of_one_le_right (by omega) hr
  rw [add_mul,one_mul,mul_comm R W] at ht
  rw [show 4*(N+8) = 2*W by unfold W; omega,mul_assoc]
  omega

omit [NeZero L] in
theorem excursion_bounds (Q D : ℕ) (hr : 0 < R) (hu : L ≤ spanFactor N * R) :
    excursionCost Q D N L R * (L:ℝ)^2 ≤ coilPrice Q D N * (R:ℝ)^2 ∧
      excursionCost Q D N L R * L ≤ coilPrice Q D N * R := by
  have hp := space_nonneg Q D
  have ht : (L:ℝ) ≤ spanFactor N * (R:ℝ) := by exact_mod_cast hu
  have hn : (1:ℝ) ≤ spanFactor N := by exact_mod_cast (show 1 ≤ spanFactor N by unfold spanFactor; omega)
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 3)
    (by positivity : 0 ≤ 18*(N+1:ℝ)^2*spaceCost Q D)
  have he := (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2).trans
    ((mul_pow _ _ 2).le.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn (by decide : 2 ≤ 3)) (sq_nonneg _)))
  have hw := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 18*(N+1:ℝ)^2*spaceCost Q D)
  unfold excursionCost coilPrice
  constructor <;> rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] <;> linarith only [hh,hw]

end Sweep.Chain
