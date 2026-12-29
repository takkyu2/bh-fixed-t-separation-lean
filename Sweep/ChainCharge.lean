module

public import Sweep.ChainCenter

/-! # Collecting charges at lattice sites and controlling the sampling error -/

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

def collect (s : X → Site L) (q : X → ℂ) (z : Site L) := ∑ x ∈ univ with s x = z, q x

omit [NeZero L] in
theorem collect_pair (s : X → Site L) (q : X → ℂ) (f : Site L → ℂ) :
    ∑ z, collect s q z * f z = ∑ x, q x * f (s x) := by
  conv_rhs => rw [← sum_fiberwise (s := univ) s]
  refine sum_congr rfl fun z _ => ?_
  rw [collect,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

omit [NeZero L] in
theorem collect_sum (s : X → Site L) (q : X → ℂ) :
    ∑ z, collect s q z = ∑ x, q x := by
  simpa only [mul_one] using collect_pair s q (fun _ => 1)

theorem Compare.lift (h : Compare K s b Q) (hk : Markov K) (hu : ∑ x, u x = 0) :
    sobolev (fun z => (u (b z):ℂ)) ≤ 5 * (Q:ℝ)^3 * energy K u := by
  rw [sobolev,grid_eq (fun z => u (b z))]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have ht := (h.2.2.1.sum (fun x => u x ^ 2) fun _ => sq_nonneg _).trans
    (mul_le_mul_of_nonneg_left (h.gap hk u hu) (Nat.cast_nonneg Q))
  have hh : (1/(L:ℝ))^2 * (Q * (4 * (Q:ℝ)^2 * (L:ℝ)^2 * energy K u)) =
      4 * (Q:ℝ)^3 * energy K u := by
        have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
        field_simp
  have hm : (Q:ℝ) ≤ (Q:ℝ)^3 := le_self_pow₀ (by exact_mod_cast h.1) (by decide)
  have hg : grid (fun z => u (b z)) ≤ Q * energy K u := h.2.2.2.2 u
  have hd := mul_le_mul_of_nonneg_left ht (sq_nonneg (1/(L:ℝ)))
  rw [hh] at hd
  linarith only [hg,hd,mul_le_mul_of_nonneg_right hm (hk.energy_pos u)]

theorem charge_error (q : X → ℂ) (u : X → ℝ) :
    ‖∑ x, q x * u x‖ ^ 2 ≤ (∑ x, ‖q x‖ ^ 2) * square u := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  simpa only [square,sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun x => ‖q x‖) (fun x => |u x|)

end Sweep.Chain
