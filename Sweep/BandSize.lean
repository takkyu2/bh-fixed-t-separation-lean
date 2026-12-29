module

public import Sweep.BandLimit

/-! # Polynomial windows for the finite spectral estimate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial.Bands
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Wind.Scale Patch Sweep.Chain
set_option exponentiation.threshold 131072
variable {L t a b p j m n Q N D : ℕ} {A : Bands} {R β : ℝ}


def gapSize (t : ℕ) := t^30000
def blockSize (t : ℕ) := t^60000

structure Input (A : Bands) (L D : ℕ) : Prop where
  large : 512128 ≤ A.t
  boxes : A.Q ≤ A.t
  length : A.m ≤ A.t
  depth : A.N ≤ A.t
  cutoff : A.H = A.t^1000
  count : A.H ≤ D
  density : A.r = Window.coarse L D
  mass : Window.Range L D A.Q A.m
  steps : window A.Q L ≤ 2^A.N
  bottom : (A.t:ℝ)^100000 ≤ A.R
  top : A.R ≤ L

theorem close_sum (ht : 2 ≤ t) (ha : a ≤ t^n) (hb : b ≤ t^n) : a+b ≤ t^(n+1) := by
  rw [pow_succ']
  exact (Nat.add_le_add ha hb).trans (by rw [← two_mul]; exact Nat.mul_le_mul_right _ ht)

theorem close_width (ht : 5 ≤ t) (ha : a ≤ t^n) : width a ≤ t^(n+1) := by
  have hx := Nat.one_le_pow n t (show 0 < t by omega)
  rw [pow_succ']
  exact le_trans (b := 5*t^n) (by unfold width; omega) (Nat.mul_le_mul_right _ ht)

theorem close_room (ht : 5 ≤ t) (hq : Q ≤ t) (ha : a ≤ t^n) :
    Resolvent.room Q a ≤ t^((n+1)*3+1) := by
  rw [pow_succ,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (close_width ht ha) _) hq

namespace Input
variable (h : A.Input L D)
include h

theorem five : 5 ≤ A.t := le_trans (by decide) h.large
theorem one : 1 ≤ A.t := le_trans (by decide) h.large
theorem pos : 0 < A.t := h.one
theorem rpos : (0:ℝ) < A.t := Nat.cast_pos.mpr h.pos
theorem rone : (1:ℝ) ≤ A.t := Nat.one_le_cast.mpr h.one
theorem rtwo : (2:ℝ) ≤ A.t := by exact_mod_cast (le_trans (by decide : 2 ≤ 5) h.five)
theorem two : 2 ≤ A.t := le_trans (by decide) h.large

theorem bounded {i j : ℕ} (hij : i ≤ j) : A.t^i ≤ A.t^j :=
  Nat.pow_le_pow_right h.pos hij

theorem room_for {i : ℕ} (hi : i ≤ 100000) : A.t^i ≤ L := by
  have : A.t^100000 ≤ L := by exact_mod_cast h.bottom.trans h.top
  exact (h.bounded hi).trans this

end Input

end Mott.Spatial.Bands
