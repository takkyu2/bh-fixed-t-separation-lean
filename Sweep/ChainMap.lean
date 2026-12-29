module

public import Sweep.ChainHeat

/-! # Comparison of vertex masses on a chain and its cubic image -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {Y : Type} [Fintype Y] {Q L : ℕ} {p : X → Y}

def countAt (p : X → Y) (z : Y) := #{x | p x = z}

def Crowded (p : X → Y) (Q : ℕ) := ∀ z, countAt p z ≤ Q

theorem Crowded.sum (hp : Crowded p Q) (f : Y → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ x, f (p x) ≤ Q * ∑ z, f z := by
  rw [← sum_fiberwise (s := univ) p,mul_sum]
  refine sum_le_sum fun z _ => ?_
  have hh : ∑ x ∈ univ with p x = z, f (p x) = ∑ _x ∈ univ with p _x = z, f z :=
    sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [hh,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hp z)) (hf z)

def Compare (K : Matrix X X ℝ) (p : X → Site L) (b : Site L → X) (Q : ℕ) :=
  1 ≤ Q ∧ Crowded p Q ∧ Crowded b Q ∧
    (∀ u, (∑ x, (u x - u (b (p x)))^2) ≤ Q * energy K u) ∧
    ∀ u, Current.grid (u ∘ b) ≤ Q * energy K u

variable {s : X → Site L} {b : Site L → X}

theorem Compare.square (h : Compare K s b Q) (u : X → ℝ) (c : ℝ) :
    ∑ x, (u x - c)^2 ≤ 2 * Q * energy K u + 2 * Q * ∑ z, (u (b z) - c)^2 := by
  have ha := h.2.2.2.1 u
  have hb := h.2.1.sum (fun z => (u (b z) - c)^2) (fun _ => sq_nonneg _)
  have hc : ∑ x, (u x - c)^2 ≤
      2 * ∑ x, (u x - u (b (s x)))^2 + 2 * ∑ x, (u (b (s x)) - c)^2 := by
    simp only [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun x _ => by linarith only [sq_nonneg (u x - 2 * u (b (s x)) + c)]
  linarith only [ha,hb,hc]

end Sweep.Chain
