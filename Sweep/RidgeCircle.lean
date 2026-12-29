module

public import Sweep.SpaceGreen

/-! # Signed local height from the distance to a rotated origin -/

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

def altitude (y z : Fin L) := ringSep 0 ((z-y) + (⟨L/4,by have := NeZero.pos L; omega⟩ : Fin L))

theorem alt_diff (x y z : Fin L) : altitude y x ≤ altitude y z + ringSep x z := by
  let d : Fin L := ⟨L/4,by have := NeZero.pos L; omega⟩
  have h := ringSep_triangle 0 (z-y+d) (x-y+d)
  rw [Mott.Circle.dist_shift,sub_eq_add_neg,sub_eq_add_neg,Mott.Circle.dist_shift,
    Mott.Circle.dist_symm z x] at h
  simpa only [altitude,sub_eq_add_neg,d] using h

theorem alt_value (y z : Fin L) (h : 8 * ringSep y z ≤ L) :
    ∃ k : ℤ, (altitude y z:ℤ) = (z.val:ℤ) - y.val + L/4 + L*k := by
  have hz := Mott.Circle.dist_difference z y
  rw [Mott.Circle.dist_symm z y] at hz
  rw [hz] at h
  unfold altitude
  set a := z-y
  have e : ∃ k : ℤ, (a.val:ℤ) = (z.val:ℤ) - y.val + L*k := by
    rcases le_or_gt y z with hl|hl
    · use 0
      rw [show a.val = z.val-y.val from Fin.sub_val_of_le hl]
      omega
    use 1
    rw [show a = -(y-z) from (neg_sub _ _).symm,Fin.val_neg',Fin.sub_val_of_le hl.le,
      Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨k,hk⟩ := e
  have h₀ : (L:ℤ)/4 = ((L/4:ℕ):ℤ) := by omega
  rw [h₀]
  simp only [ringSep,Nat.dist,Fin.val_zero,Fin.val_add_eq_ite] at h ⊢
  split
  · refine ⟨k-1,?_⟩
    rw [mul_sub,mul_one]
    omega
  refine ⟨k,?_⟩
  omega

end Sweep.Chain
