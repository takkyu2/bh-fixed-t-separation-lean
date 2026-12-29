module

public import Sweep.WholeCrowd

/-! # A two-threshold local estimate with no site occupation cutoff -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}



open Cylinder

namespace Stack
variable {B₀ B₁ : Stack ι (Fin m) p N M H} {e : Perm (Port p N M)}
  {A₀ : Fin m → Point → Prop} {ε δ : ℝ} {V : Finset Node} {j : Fin m}


variable {q l r : ℕ}
  {u : Occ (Site L) q} {σ : Toss ι → Wiring q} {Z₀ : Fin q ↪ Port p N M}
  [Fintype ι] [NeZero L] [NeZero m] [NeZero q]


variable {j₀ : ℕ}

open Marked
namespace Realized
variable (h : Realized B₀ B₁ e ℓ A₀ u σ C S ε P Z₀)
  (hb : Bands ℓ j₀ r) (hi : m ≤ ℓ.b^j₀) (hn₀ : 8*(r+1) ≤ n)
  (hr : 0 < r) (hd : 0 ≤ δ) (hq : ℓ.cost*2 ≤ r*δ^2)
include h hb hi hn₀ hr hd hq


omit [NeZero q] in
theorem middle_site {a : ℕ} (ha : 0 < a) {D : ℝ} (hD : 0 < D) (t : ℕ) (s : Site L) :
    (fair ι).law.eval (fun c => Marked.count a s (place u) (σ c) -
      Marked.count t s (place u) (σ c)) ≤
      ((number u s:ℝ) * (crowd u (radius ℓ j₀ n) s / (a:ℝ)) + (number u s:ℝ)^2 / D) +
      D * (δ + ℓ.noise j₀ n (ε^3) + flag (¬ℓ.clear4 j₀ n (Cylinder.pad A₀) (coords s))) +
      (fair ι).law.eval (fun c => ∑ i ∈ seatsAt u s,
        flag (Z₀ i ∈ shadow (B₀.machine.run c ^ (N+1)) (t*m*(M+1)) P)) := by
  simp_rw [diff_seats]
  let Z := δ + ℓ.noise j₀ n (ε^3) + flag (¬ℓ.clear4 j₀ n (Cylinder.pad A₀) (coords s))
  have hz : 0 ≤ Z := add_nonneg (add_nonneg hd (ℓ.noise_nonneg j₀ n
    (pow_nonneg h.both.costs.positive.le 3))) (flag_nonneg _)
  by_cases he : (number u s:ℝ) ≤ D
  swap
  · refine ((fair ι).law.eval_upper (fair ι).total (a := (number u s:ℝ)) ?_).trans
      (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le
        (by positivity) ((le_div_iff₀ hD).mpr ?_)) (mul_nonneg hD.le hz))
      ((fair ι).law.eval_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nonneg _))
    · intro c _
      refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun i _ => ?_)).trans_eq
        (by simp [seats_count])
      exact (sub_le_self _ (flag_nonneg _)).trans (flag_unit _).2
    rw [sq]; exact mul_le_mul_of_nonneg_left (le_of_not_ge he) (by positivity)
  rw [Weighted.eval_sum,Weighted.eval_sum]
  let B := (crowd u (radius ℓ j₀ n) s:ℝ) / a
  let f := fun i => (fair ι).law.eval (fun c =>
        flag (Z₀ i ∈ shadow (B₀.machine.run c ^ (N+1)) (t*m*(M+1)) P))
  refine (sum_le_sum (g := fun i => B+Z+f i) ?_).trans ?_
  · intro i h'
    have hi' := h.middle_label hb hi hn₀ hr hd hq ha t i
    rw [(mem_filter.mp h').2] at hi'
    exact hi'
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,seats_count,mul_add]
  exact add_le_add_left (add_le_add (le_add_of_nonneg_right (by positivity))
    (mul_le_mul_of_nonneg_right he hz)) _

end Realized
end Stack
end Atlas
end Mott

