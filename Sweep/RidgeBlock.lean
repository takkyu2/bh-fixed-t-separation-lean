module

public import Sweep.RidgeTwo

/-! # Estimate at any nonwrapping interval including the two endpieces -/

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

theorem Compare.interval (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hd : L ≤ 2^D) (f : Site L → ℝ) (i : Axis)
    (hw : 0 < c) (he : 0 < e) (hp : 0 ≤ B)
    (hH : 2*H ≤ n+1) (hR : H ≤ R) (hn : n ≤ window Q L) (ht : n ≤ t)
    (hu : ∀ k, n ≤ 2*k+1 → ∀ x y, (slow K^k) x y ≤ B) (hj : j+h ≤ n) (hh : h ≤ H) :
    |(h:ℝ) * rooted K ((f ∘ s)*q₃ i) (n-1) -
      (Chain.anchor (slow K) (originGauge s i f R) n (j+h) -
       Chain.anchor (slow K) (originGauge s i f R) n j)| ≤
      blockCost H R t c e * (B * price s q₃ Q D f) +
        512*H*e * distant K s R (slopeAt s D f) j (n-j) := by
  let k := n-(j+h)
  have hx : j+h+k = n := by unfold k; omega
  have h₁ := (hs.2 i).slot_split hk hs.1 hd f (hh.trans hR) hw he j k
  rw [slot_corrected,hx] at h₁
  have h₂ := hc.insert_bound hk hs hd f i (by omega : h ≤ window Q L)
    hw hp (k := k) (j := j) (hu (k+j) (by omega))
  have h₃ := hc.double_bound hk hs D R h f (show j+(h+k) ≤ window Q L by omega)
    hw he hp (fun k' hk' => hu k' (by omega))
  refine (h₁.trans (add_le_add h₂ h₃)).trans ?_
  rw [← add_assoc,← add_mul,show j+(h+k) = n by omega,show h+k = n-j by omega]
  have hv := price_pos s q₃ Q D f
  refine add_le_add (mul_le_mul_of_nonneg_right (block_mono (R := R)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hw he (Nat.cast_le.mpr hh) (Nat.cast_le.mpr ht))
      (mul_nonneg hp hv)) (mul_le_mul_of_nonneg_right ?_ (distant_pos hk s R
        (fun x => slope_pos _ _ (s x)) j (n-j)))
  gcongr

end Sweep.Chain
