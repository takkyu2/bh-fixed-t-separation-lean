module

public import Sweep.RidgePair
public import Sweep.RidgeFar

/-! # Squared displacement between two positions of a bridge -/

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

variable {q₃ : Axis → X → ℝ}

variable {k h H : ℕ} {e c B : ℝ}

def pairTravel (K : Matrix X X ℝ) (s : X → Site L) (j k : ℕ) :=
  twoPoint (slow K) j k (fun x y => (separation (s x) (s y):ℝ)^2)

omit [NeZero L] in
theorem travel_flip (K : Matrix X X ℝ) (s : X → Site L) (j k : ℕ) :
    pairTravel K s j k = pairTravel K s k j := by
  rw [pairTravel,pairTravel,pair_flip]
  congr 1
  funext x y
  rw [show separation (s y) (s x) = separation (s x) (s y) from sep_symm _ _]

theorem Compare.travel_left (h : Compare K s b Q) (hk : Markov K)
    (hc : Cubic K s q₃) (hj : j ≤ window Q L) (hp : 0 ≤ B)
    (hu : ∀ x y, (slow K^k) x y ≤ B) :
    pairTravel K s j k ≤ B * (j * journey s q₃ Q) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.traverse hk hc hj) hp)
  rw [pairTravel,twoPoint,sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [show separation (s x) (s y) = separation (s y) (s x) from sep_symm _ _]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu _ _)
    ((hk.slow_markov.pow j).1 y x)) (sq_nonneg _)).trans_eq (by ring)

theorem Compare.pair_bound (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hn : j+k ≤ window Q L) (hp : 0 ≤ B)
    (hu : ∀ l, j+k ≤ 2*l+1 → ∀ x y, (slow K^l) x y ≤ B) :
    pairTravel K s j k ≤ B * (((j+k:ℕ):ℝ) * journey s q₃ Q) := by
  have ht := journey_pos s q₃ Q
  rcases le_total j k with he|he
  · exact (hc.travel_left hk hs (by omega : j ≤ window Q L) hp (hu k (by omega))).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (by omega)) ht) hp)
  rw [travel_flip]
  exact (hc.travel_left hk hs (by omega : k ≤ window Q L) hp (hu j (by omega))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by omega)) ht) hp)

end Sweep.Chain
