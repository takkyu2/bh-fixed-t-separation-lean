module

public import Sweep.CoilSize
public import Sweep.ChainConstant

/-! # A winding trace whose square costs just one spatial energy -/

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

theorem Compare.winding_sum (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hd : L ≤ 2^D) (hn : window Q L ≤ 2^N) (hl : spanFactor N ≤ L) (i : Axis) :
    let A := ∑ j ∈ range (window Q L), |rooted K (q₃ i) j|
    (L:ℝ)^2 * A ≤ coilPrice Q D N * journey s q₃ Q ∧
      A ≤ coilPrice Q D N * Q * (L:ℝ)^2 := by
  obtain ⟨R,hr,h₁,h₂,h₃⟩ := radius_choice hl
  have hl' : 8 ≤ L := by unfold spanFactor at hl; omega
  have hp := journey_pos s q₃ Q
  have hw := space_nonneg Q D
  have h₀ : (0:ℝ) < L := side_pos _
  have ha : 0 ≤ excursionCost Q D N L R := by unfold excursionCost; positivity
  have he := hc.coil_sum hk hs.1 (hs.2 i) hd hl' hr h₁ h₂ hn
    (by positivity : 0 ≤ journey s q₃ Q / (R:ℝ)^2) (fun m hm => by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
      exact hc.remote_energy hk hs R hm)
  have ht := hc.coil_sum hk hs.1 (hs.2 i) hd hl' hr h₁ h₂ hn
    (by positivity : 0 ≤ Q * (L:ℝ)^3 / R) (fun m _ => by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
      exact (remote_speed hk hs.1 R _).trans
        (mul_le_mul_of_nonneg_left hc.count (Nat.cast_nonneg _)))
  obtain ⟨hx,hy⟩ := excursion_bounds Q D hr h₃
  refine ⟨(mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_,ht.trans ?_⟩
  · rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hx hp]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ Q * (L:ℝ)^2)]

theorem Compare.winding_square (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hd : L ≤ 2^D) (hn : window Q L ≤ 2^N) (hl : spanFactor N ≤ L) (i : Axis)
    (ha : 1/2 ≤ d) (he : d < 1) :
    ‖shortTrace K d (window Q L) (fun x => q₃ i x)‖^2 ≤
      (coilPrice Q D N)^2 * Q * journey s q₃ Q := by
  obtain ⟨h₁,h₂⟩ := hc.winding_sum hk hs hd hn hl i
  have hp := coilPrice_pos Q D N
  have ht := short_real ha he K (q₃ i) (window Q L)
  have hw := mul_le_mul h₁ h₂ ((norm_nonneg _).trans ht)
    (mul_nonneg hp (journey_pos s q₃ Q))
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) ht 2)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (Current.side_pos L))
  linarith only [hw]

end Sweep.Chain
