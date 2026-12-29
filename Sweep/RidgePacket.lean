module

public import Sweep.RidgeDual

/-! # Spatial charge of an arbitrary weighted set of return times -/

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

def packet (K : Matrix X X ℝ) (q : X → ℝ) (S : Finset ℕ) (a : ℕ → ℝ) (x : X) :=
  ∑ j ∈ S, a j * (q x * (K * slow K ^ j) x x / 2)

theorem packet_pair (K : Matrix X X ℝ) (q v : X → ℝ) (S : Finset ℕ) (a : ℕ → ℝ) :
    (∑ x, packet K q S a x * v x) = ∑ j ∈ S, a j * rooted K (v*q) j := by
  simp only [packet,sum_mul,rooted,Pi.mul_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_div,mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem packet_test {a : ℕ → ℝ} (ha : ∀ j ∈ S, |a j| ≤ 1) (K : Matrix X X ℝ) (q v : X → ℝ) :
    (∑ x, packet K q S a x * v x) ≤ ∑ j ∈ S, |rooted K (v*q) j| := by
  rw [packet_pair]
  exact sum_le_sum fun j hj => (le_abs_self _).trans
    ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) (ha j hj)))

theorem Compare.tail_test (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hd : L ≤ 2^D) (hz : 1 ≤ z) (hS : ∀ j ∈ S, z^32 ≤ j+1 ∧ j+1 ≤ window Q L)
    (f : Site L → ℝ) (i : Axis) :
    (∑ j ∈ S, |rooted K ((f ∘ s)*q₃ i) j|) ≤
      2*(decayFactor Q D * price s q₃ Q D f) / z := by
  have hh : ∀ n ∈ S.image Nat.succ, z^32 ≤ n ∧ n ≤ window Q L := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact hS j hj
  have hu := band_tail (f := fun n => |rooted K ((f ∘ s)*q₃ i) (n-1)|)
    (mul_nonneg (decay_nonneg Q D) (price_pos _ _ _ _ _))
    (fun z hz S => hc.dyadic hk hs hd f i hz) hz hh
  rw [sum_image Nat.succ_injective.injOn] at hu
  exact hu

end Sweep.Chain
