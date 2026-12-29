module

public import Sweep.FoldWedge
public import Sweep.ScaleOrder

/-! # A growing marking scale with algebraic savings -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


namespace FilmEnergy

def marks (L : ℕ) := ⌊(L:ℝ)^(1/2400:ℝ)⌋₊

theorem marks_side (L : ℕ) : (marks L)^2400 ≤ L := by
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (marks L))
    (Nat.floor_le (by positivity : (0:ℝ) ≤ (L:ℝ)^(1/2400:ℝ))) 2400
  rw [← Real.rpow_mul_natCast (by positivity), show (1/2400:ℝ)*(2400:ℕ) = 1 by norm_num,
    Real.rpow_one] at hh
  exact_mod_cast hh

theorem mark_growth (a : ℕ) :
    ∀ᶠ L : ℕ in atTop, (Nat.log 2 L)^(a+2) ≤ marks L ∧
      (Nat.log 2 L:ℝ)^a * (L:ℝ)^(1/4800:ℝ) ≤ marks L := by
  have h := log_power_zero (a+2) (δ:=1/4800) (by norm_num)
  filter_upwards [h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),eventually_ge_atTop 2]
    with L hl hL
  have h₀ : 0 < L := by omega
  have h₁ : 1 ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) hL
  have hu : (Nat.log 2 L:ℝ)^(a+2) ≤ 1/2*(L:ℝ)^(1/4800:ℝ) :=
    (div_le_iff₀ (by positivity)).mp (Set.mem_Iic.mp hl)
  have hv : (1:ℝ) ≤ (Nat.log 2 L:ℝ)^(a+2) := one_le_pow₀ (by exact_mod_cast h₁)
  have h₂ : (1:ℝ) ≤ (L:ℝ)^(1/4800:ℝ) := by linarith
  have hp := mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ (L:ℝ)^(1/4800:ℝ) by positivity)
  rw [mul_assoc (1/2:ℝ),← Real.rpow_add (by positivity),show (1/4800:ℝ)+1/4800=1/2400 by norm_num]
    at hp
  have hx := le_mul_of_one_le_right (zero_le_one.trans hv) h₂
  have hy : (L:ℝ)^(1/2400:ℝ) < (marks L:ℝ)+1 := Nat.lt_floor_add_one _
  constructor
  · exact_mod_cast (show (Nat.log 2 L:ℝ)^(a+2) ≤ marks L by linarith only [hv,hp,hx,hy])
  refine le_trans ?_ (show (Nat.log 2 L:ℝ)^(a+2)*(L:ℝ)^(1/4800:ℝ) ≤ marks L by
    linarith only [hp,hx,hy,hv])
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast h₁)
    (Nat.le_add_right _ _)) (by positivity)

end FilmEnergy

end Sweep
