module

public import Sweep.LevelSlope

/-! # A uniform adjacent-sector estimate at a centered fugacity -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Weighted
set_option synthInstance.maxSize 512

variable {Ω : Type} {P : Weighted Ω} {Q : Ω → ℤ} {X Y : Ω → ℝ} {a b v u : ℝ}

def slopeCost (b : ℝ) := b * (b + 2*spread b) * centralCost b

theorem slopeCost_pos (hb : 1 ≤ b) : 0 < slopeCost b := by
  have hp := spread_pos hb
  have hc := centralCost_pos hb
  have hb' := zero_lt_one.trans_le hb
  unfold slopeCost
  positivity

theorem Regular.slope (h : P.Regular Q X Y b v a) (hl : 2*b*spread b < v)
    (hv : 1 ≤ v) (hu : 0 < u) (hu' : u^2 = v) (k : ℤ) :
    u * |P.level Q (k+1) - P.level Q k| ≤ slopeCost b * P.level Q 0 := by
  have hp := h.scale
  have hb := zero_lt_one.trans_le h.bound
  have ha : 0 < a := pos_of_mul_pos_right ((sq_pos_of_pos hp).trans_le h.many) hb.le
  have hx := h.toSlides.neighbor k a (u*v)
  rw [abs_mul,abs_of_pos (mul_pos hu hp),abs_mul,abs_of_pos ha] at hx
  have hs : (u*v)^2 * (P.level Q (k+1) + P.level Q k) ≤ 2*spread b*v^2*P.total := by
    rw [mul_pow,hu']
    have ht := mul_le_mul_of_nonneg_left (add_le_add (h.upper (k+1)) (h.upper k)) (sq_nonneg v)
    linarith only [ht]
  have hc : u*v*(a*|P.level Q (k+1) - P.level Q k|) ≤
      (b + 2*spread b)*v^2 * (centralCost b * v * P.level Q 0) := by
    refine (hx.trans (add_le_add h.moment hs)).trans ?_
    convert mul_le_mul_of_nonneg_left (h.lower hl hv)
      (show 0 ≤ (b + 2*spread b)*v^2 from by have := spread_pos h.bound; positivity) using 1
    ring
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  calc
    _ = v^2 * (u*v*|P.level Q (k+1)-P.level Q k|) := by ring
    _ ≤ b*a * (u*v*|P.level Q (k+1)-P.level Q k|) :=
      mul_le_mul_of_nonneg_right h.many (by positivity)
    _ ≤ _ := by
      unfold slopeCost
      linarith only [mul_le_mul_of_nonneg_left hc hb.le]

end Mott.Weighted

