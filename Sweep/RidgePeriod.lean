module

public import Sweep.RidgeBlock

/-! # Spatial closed-current estimate for an entire period -/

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

theorem Compare.period (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hd : L ≤ 2^D) (f : Site L → ℝ) (i : Axis)
    (hw : 0 < c) (he : 0 < e) (hp : 0 ≤ B) (h₁ : 1 ≤ H)
    (hH : 2*H ≤ n+1) (hR : H ≤ R) (hn : n ≤ window Q L) (ht : n ≤ t)
    (hu : ∀ k, n ≤ 2*k+1 → ∀ x y, (slow K^k) x y ≤ B) :
    (n:ℝ)*H * |rooted K ((f ∘ s)*q₃ i) (n-1)| ≤
      2*t * (blockCost H R t c e * (B * price s q₃ Q D f)) +
        512*H*e * ∑ j ∈ range n, distant K s R (slopeAt s D f) j (n-j) := by
  let V := originGauge s i f R
  let F := fun j => 512*(H:ℝ)*e * distant K s R (slopeAt s D f) j (n-j)
  let r := blockCost H R t c e * (B * price s q₃ Q D f)
  have hr : 0 ≤ r := mul_nonneg (block_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) hw.le he.le)
    (mul_nonneg hp (price_pos _ _ _ _ _))
  have hh : F 0 = 0 := by unfold F; rw [distant_zero,mul_zero]
  have ha := cover_average (a := rooted K ((f ∘ s)*q₃ i) (n-1)) h₁ (by omega : H ≤ n)
    hr (anchor_end (slow K) V n) hh (fun j l hj hl => hc.interval hk hs hd f i hw he hp
      hH hR hn ht hu hj hl)
  refine ha.trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) zero_le_two) hr) ?_)
  exact (mul_sum _ _ _).symm.le

end Sweep.Chain
