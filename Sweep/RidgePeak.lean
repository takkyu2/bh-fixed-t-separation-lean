module

public import Sweep.RidgeBudget

/-! # Uniform transition estimate on every dyadic return band -/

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

def heatFactor (Q : ℕ) := 512128 * 80^3 * (Q:ℝ)^6

theorem heatFactor_pos (Q : ℕ) : 0 ≤ heatFactor Q := by unfold heatFactor; positivity

theorem Compare.peak (h : Compare K s b Q) (hk : Markov K)
    (ht : t ≤ window Q L) (hn : t ≤ 2*n+1) (x y : X) :
    (Real.sqrt t)^3 * (slow K ^ n) x y ≤ heatFactor Q := by
  obtain ⟨r,hr,hl,hu,hv⟩ := radius ht
  have hp : (slow K ^ n) x y ≤ 512128 * (Q:ℝ)^3 / (r:ℝ)^3 := by
    rcases hv with rfl|hv
    · refine ((hk.slow_markov.pow n).le_one x y).trans ?_
      simp only [Nat.cast_one,one_pow,div_one]
      exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by exact_mod_cast h.1))
    exact h.range_heat hk hr hl (by omega) x y
  refine (mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hu _) hp
    ((hk.slow_markov.pow n).1 _ _) (by positivity)).trans_eq ?_
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  unfold heatFactor
  field_simp

theorem Compare.peak_band (h : Compare K s b Q) (hk : Markov K) {z : ℕ}
    (hz : 0 < z) (ht : z^32 ≤ window Q L) (hn : z^32 ≤ 2*n+1) (x y : X) :
    (slow K ^ n) x y ≤ heatFactor Q / (z:ℝ)^48 := by
  have hu := h.peak hk ht hn x y
  have he : Real.sqrt ((z^32:ℕ):ℝ) = (z:ℝ)^16 := by
    rw [Nat.cast_pow,show (z:ℝ)^32 = ((z:ℝ)^16)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [he,← pow_mul] at hu
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hu

end Sweep.Chain
