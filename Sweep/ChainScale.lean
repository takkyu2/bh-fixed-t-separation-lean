module

public import Sweep.ChainScreen

/-! # Explicit three-dimensional scale of the long trace error -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

variable [DecidableEq X]

theorem Renew.screen_bound (h : Renew d K R) (hk : Markov K) (hd : 1/2 ≤ d)
    (he : d < 1) (hg : Gap K a) (ha : 0 ≤ a) (ht : Markov A) (hu : Uniform A w)
    (hw : 0 ≤ w) (hc : Commute R A) (L : ℕ) :
    screen K L (fun x => smooth R (A*A) d x x) ≤
      (1/(L:ℝ))^2 * (Fintype.card X * (4*a*w)^2) + 64 * Fintype.card X * a * w^2 := by
  have hh := sum_le_sum (s := univ) fun x _ => pow_le_pow_left₀ (abs_nonneg _)
    (h.point hk hd he hg ha ht hu hc x x) 2
  simp only [sq_abs,sum_const,card_univ,nsmul_eq_mul] at hh
  exact add_le_add (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
    (h.diagonal hk hd he hg ha ht hu hw hc)

theorem screen_scale {l q N : ℝ} (hl : 0 < l) (hq : 1 ≤ q)
    (hn : N ≤ q*l^3) (ha : a = 4*q^2*l^2) (hw : w = 512128*q^3/l^3) :
    (1/l)^2 * (N * (4*a*w)^2) + 64 * N * a * w^2 ≤ 512 * 512128^2 * q^11 / l := by
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (sq_nonneg (4*a*w)))
    (sq_nonneg (1/l))
  have h₂ := mul_le_mul_of_nonneg_right hn (show 0 ≤ 64*a*w^2 by rw [ha]; positivity)
  refine le_trans (b := (1/l)^2 * (q*l^3 * (4*a*w)^2) + 64 * (q*l^3) * a * w^2)
    (by linarith only [h₁,h₂]) ?_
  rw [ha,hw]
  have hq' := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hq) (show 0 ≤ q^9 by positivity)
  field_simp
  nlinarith only [hq',one_le_pow₀ (n := 2) hq]

end Sweep.Chain
