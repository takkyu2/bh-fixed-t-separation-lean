module

public import Sweep.RidgePeriod

/-! # Joint estimate on a band of lengths before choosing its spatial parameters -/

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

def bandCost (t H R c e B G : ℝ) :=
  t * (2*t * (blockCost H R t c e * B)) + 512*H*e * (t * (G / R * 2))

theorem Compare.batch (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hd : L ≤ 2^D) (f : Site L → ℝ) (i : Axis)
    (hw : 0 < c) (he : 0 < e) (hp : 0 ≤ B) (h₁ : 1 ≤ H) (hR : H ≤ R)
    {S : Finset ℕ} (hS : ∀ n ∈ S, 2*H ≤ n+1 ∧ n ≤ window Q L ∧ n ≤ t)
    (hu : ∀ n ∈ S, ∀ k, n ≤ 2*k+1 → ∀ x y, (slow K^k) x y ≤ B) :
    (∑ n ∈ S, (n:ℝ)*H * |rooted K ((f ∘ s)*q₃ i) (n-1)|) ≤
      bandCost t H R c e B (spaceCost Q D) * price s q₃ Q D f := by
  have ht := sum_le_sum (s := S) fun n hn =>
    hc.period hk hs hd f i hw he hp h₁ (hS n hn).1 hR (hS n hn).2.1 (hS n hn).2.2 (hu n hn)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at ht
  have hv := hc.far_sum hk hs.1 hd (h₁.trans hR)
    (g := slopeAt s D f) (fun x => slope_pos _ _ _) (fun n hn => (hS n hn).2.2)
    (fun n hn => (hS n hn).2.1)
  have ha : #S ≤ t := by
    refine (card_le_card (t := Icc 1 t) ?_).trans ?_
    · intro n hn
      have := (hS n hn).1
      exact mem_Icc.mpr ⟨by omega,(hS n hn).2.2⟩
    rw [Nat.card_Icc]; omega
  have hb := block_pos (R := (R:ℝ)) (Nat.cast_nonneg H) (Nat.cast_nonneg t) hw.le he.le
  have hn := price_pos s q₃ Q D f
  have hg := space_nonneg Q D
  refine ht.trans ((add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity))
    (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (price_slope s q₃ Q D f) zero_le_two)
        (by positivity)) (by positivity))) (by positivity))).trans_eq ?_)
  unfold bandCost
  ring

end Sweep.Chain
