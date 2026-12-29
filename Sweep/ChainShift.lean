module

public import Sweep.ChainDual

/-! # Shifted charges and the zero mode of a directed chain -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current Bose

def waveCharge (s : X → Site L) (q : X → ℂ) (k : Site L) (x : X) := q x * wave (s x) k

omit [NeZero L] in
theorem wave_collect (s : X → Site L) (q : X → ℂ) (k : Site L) :
    collect s (waveCharge s q k) = modulate (collect s q) k := by
  funext z
  simp only [waveCharge,collect,modulate,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem wave_budget (s : X → Site L) (q : X → ℂ) {R : ℝ} (hr : 0 < R) (hl : R ≤ L) :
    (∑ k ∈ low L R, green k * budget s (waveCharge s q k)) ≤
      32008 * ((L^3:ℕ):ℝ) / R * budget s q := by
  have hn (k : Site L) (x : X) : ‖waveCharge s q k x‖ = ‖q x‖ := by
    rw [waveCharge,norm_mul,norm_wave,mul_one]
  simp only [budget,wave_collect,hn,mul_add,sum_add_distrib,← sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    (sum_modulate hr hl _)
  exact (low_mass L hr hl).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) hr.le)

theorem total_charge (s : X → Site L) (q : X → ℂ) :
    (L:ℝ)^2 * ‖∑ x, q x‖ ^ 2 / ((L^3:ℕ):ℝ) ≤ budget s q := by
  rw [← collect_sum s]
  exact (origin_control _).trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))

theorem Compare.low_pair (h : Compare K s b Q) (hk : Markov K) (q : X → ℂ)
    {R : ℝ} (hr : 0 < R) (hl : R ≤ L) (hu : ∑ x, u x = 0) :
    (∑ k ∈ low L R, green k * ‖∑ x, waveCharge s q k x * u x‖ ^ 2) ≤
      10 * (Q:ℝ)^3 * (32008 * ((L^3:ℕ):ℝ) / R * budget s q) * energy K u := by
  refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (h.dual hk (waveCharge s q k) hu) (green_pos k).le).trans ?_
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (wave_budget s q hr hl) (show 0 ≤ 10 * (Q:ℝ)^3 by positivity))
    (hk.energy_pos u)
  refine le_trans (le_of_eq ?_) he
  simp only [mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end Sweep.Chain
