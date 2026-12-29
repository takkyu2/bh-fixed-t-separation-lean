module

public import Sweep.CoilRise

/-! # Doubling the length of a segment without amplifying its relative error -/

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

def mismatch (K : Matrix X X ℝ) (s : X → Site L) (q : X → ℝ) (i : Axis) (h k : ℕ) :=
  sectorSum K q h k fun x y a => |a - rise s i x y|

theorem mismatch_two (hk : Markov K) (s : X → Site L) (hu : 16*R ≤ L) (q : X → ℝ)
    (i : Axis) (h k : ℕ) :
    mismatch K s q i (h+h) k ≤
      2 * (mismatch K s q i h (h+k) + 9*L*excursions K s R h (h+k)) := by
  let f := fun x y a => |a - rise s i x y|
  let g := fun x y a => f x y a + 9 * L * remote s R x y
  have ht := sector_split (F := f) (G := g) (W := g) hk q h h k (rise_bounds hu s i)
  rw [Nat.add_comm k h,← two_mul (sectorSum K q h (h+k) g)] at ht
  dsimp only [g] at ht
  rw [sector_add,sector_scale,sector_remote] at ht
  exact ht

theorem mismatch_one (hk : Markov K) (hf : Lift K q (location s i) L) (hs : UnitRange K s)
    (hl : 8 ≤ L) (k : ℕ) : mismatch K s q i 1 k = 0 := by
  have he (x y : X) : walk K q 1 x y (fun a => |a - rise s i x y|) = 0 := by
    rw [walk]
    have hh (u : X) (_ : u ∈ univ) :
        K x u * walk K q 0 u y (fun a => |q x + a - rise s i x y|) = 0 := by
      rw [walk]
      split
      next hu =>
        subst u
        rcases (hk.1 x y).eq_or_lt with h|h
        · rw [← h,zero_mul]
        have hq : Fits (location s i) L 1 x y (q x) := by simpa [Fits] using hf x y h
        have heq : q x = rise s i x y :=
          height_eq (by rw [show separation (s x) (s x) = 0 from sep_self _]; omega)
            (by have := hs x y h; omega) (by omega) (hs x y h) hq
        simp [heq]
      rw [mul_zero]
    rw [sum_eq_zero hh,walk]
    by_cases h : x = y
    · subst y; simp [rise]
    simp [h]
  simp [mismatch,sectorSum,he]

end Sweep.Chain
