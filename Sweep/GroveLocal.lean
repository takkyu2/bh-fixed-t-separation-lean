module

public import Sweep.GroveLink

/-! # Energy expended by one local coordinate chart -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain Patch
variable {X : Type} [Fintype X] {K : Matrix X X ℝ} {x y : X}
  {L j u t : ℕ} [NeZero L] {s : X → Site L} {o v : Site L}
  {r : Site L → ℕ} {f : X → ℝ} {F : Site L → ℝ}


def pathWeight (u : ℕ) := 686*(u:ℝ)^9

def localD (K : Matrix X X ℝ) (s : X → Site L) (f : X → ℝ) (o : Site L) (u : ℕ) :=
  (∑ x ∈ vicinityAt s o (u+1), fee K f x) / (u:ℝ)^5

def maxSlope (K : Matrix X X ℝ) (s : X → Site L) (f : X → ℝ) (o : Site L) (u : ℕ) :=
  pathWeight u * localD K s f o u

omit [NeZero L] in
theorem localD_pos (hk : Markov K) (s : X → Site L) (f : X → ℝ) (o : Site L) (u : ℕ) :
    0 ≤ localD K s f o u :=
  div_nonneg (sum_nonneg fun _ _ => hk.fee_pos _ _) (by positivity)

omit [NeZero L] in
theorem slope_pos (hk : Markov K) (s : X → Site L) (f : X → ℝ) (o : Site L) (u : ℕ) :
    0 ≤ maxSlope K s f o u :=
  mul_nonneg (by unfold pathWeight; positivity) (localD_pos hk _ _ _ _)

theorem width_cubic (hu : 1 ≤ u) : (width (u+1):ℝ)^3 ≤ 343*(u:ℝ)^3 := by
  have hh : (width (u+1):ℝ) ≤ 7*u := by exact_mod_cast (by unfold width; omega : width (u+1) ≤ 7*u)
  exact (pow_le_pow_left₀ (by positivity) hh 3).trans_eq (by ring)

theorem slope_factor (hu : 1 ≤ u) :
    (spanSize u:ℝ)*2*(u:ℝ)^5 ≤ pathWeight u := by
  simp only [spanSize,Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (width_cubic hu) (by positivity))
      (by positivity)) (by positivity)).trans_eq ?_
  unfold pathWeight
  ring

omit [NeZero L] in
theorem localChain.price (h : localChain K s o u) (hk : Markov K) (f : X → ℝ)
    (hc : Sweep.Chain.Connected K 2 (vicinityAt s o (u+1)) x y) :
    (f x - f y)^2 ≤ maxSlope K s f o u := by
  have hu := h.1
  have hp : 0 < (u:ℝ) := Nat.cast_pos.mpr hu
  have hq := hc.bound hk f
  rw [Nat.cast_ofNat] at hq
  refine hq.trans ?_
  rw [maxSlope,localD,← mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => hk.fee_pos _ _)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h.2.2.1) (by norm_num)) (by positivity)).trans (slope_factor hu)

end Mott.Spatial
