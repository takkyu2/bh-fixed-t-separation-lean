module

public import Sweep.CoilSplit

/-! # Controlling the failure of additivity by segments that leave a fixed ball -/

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

def rise (s : X → Site L) (i : Axis) (x y : X) := height s i x y - height s i x x

omit [Fintype X] [DecidableEq X] in
theorem rise_max (s : X → Site L) (i : Axis) (x y : X) : |rise s i x y| ≤ 3 * L :=
  (height_dist s i x x y).trans (by exact_mod_cast reach_axis (s x) (s y))

omit [Fintype X] [DecidableEq X] in
theorem rise_fits (hu : 8*R ≤ L) (h : separation (s x) (s y) ≤ R) (i : Axis) :
    Fits (location s i) L R x y (rise s i x y) := by
  obtain ⟨a,ha⟩ := height_local s i ((Nat.mul_le_mul_left 8 h).trans hu)
  obtain ⟨b,hb⟩ := height_local s i (x := x) (y := x)
    (by rw [show separation (s x) (s x) = 0 from sep_self _]; omega)
  refine ⟨(height_dist s i x x y).trans (Nat.cast_le.mpr h),a-b,?_⟩
  rw [rise,ha,hb,Int.cast_sub]
  ring

omit [Fintype X] [DecidableEq X] in
theorem rise_near {u : X} (hu : 16*R ≤ L) (h₁ : separation (s x) (s y) ≤ R)
    (h₂ : separation (s y) (s u) ≤ R) (i : Axis) :
    rise s i x u = rise s i x y + rise s i y u := by
  have he : separation (s x) (s u) ≤ R+R :=
    (sep_triangle _ (s y) _).trans (Nat.add_le_add h₁ h₂)
  have ht := height_eq (y := x) (by omega) (by omega) (by have := NeZero.pos L; omega)
    h₂ (rise_fits (by omega) h₂ i)
  rw [ht,rise,rise]
  ring

omit [Fintype X] [DecidableEq X] in
theorem rise_bounds (hu : 16*R ≤ L) (s : X → Site L) (i : Axis)
    (x y u : X) (a b : ℝ) :
    |a+b-rise s i x u| ≤
      (|a-rise s i x y| + 9*L*remote s R x y) + (|b-rise s i y u| + 9*L*remote s R y u) := by
  have hh := abs_add_le (a-rise s i x y) (b-rise s i y u)
  have ht : |a+b-rise s i x u| ≤
      |a-rise s i x y| + |b-rise s i y u| + 9*L := by
    rw [abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (rise_max s i x u)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (rise_max s i x y)
    obtain ⟨h₅,h₆⟩ := abs_le.mp (rise_max s i y u)
    obtain ⟨h₇,h₈⟩ := abs_le.mp hh
    constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  unfold remote
  split_ifs with h₁ h₂
  · linarith only [ht,Nat.cast_nonneg (α := ℝ) L]
  · linarith only [ht]
  · linarith only [ht]
  rename_i h₂
  rw [rise_near hu (le_of_not_gt h₁) (le_of_not_gt h₂) i,add_sub_add_comm,
    mul_zero,add_zero,add_zero]
  exact hh

end Sweep.Chain
