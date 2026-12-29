module

public import Sweep.ChainSides

/-! # The smoothed diagonal has low Dirichlet energy -/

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

theorem Renew.side (h : Renew d K R) (hk : Markov K) (hd : 1/2 ≤ d)
    (he : d < 1) (hg : Gap K a) (ha : 0 ≤ a) (ht : Markov A) (hu : Uniform A w)
    (hw : 0 ≤ w) :
    sideCost K (smooth R (A*A) d) ≤ 16 * Fintype.card X * a * w^2 := by
  rw [smooth_add ht]
  refine (side_gradient hk hu _).trans
    ((mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun z _ =>
      h.smoothing hk hd he hg ha ht hu z) hw).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

theorem Renew.diagonal (h : Renew d K R) (hk : Markov K) (hd : 1/2 ≤ d)
    (he : d < 1) (hg : Gap K a) (ha : 0 ≤ a) (ht : Markov A) (hu : Uniform A w)
    (hw : 0 ≤ w) (hc : Commute R A) :
    energy K (fun x => smooth R (A*A) d x x) ≤ 64 * Fintype.card X * a * w^2 := by
  have h₁ := h.side hk hd he hg ha ht hu hw
  have h₂ := h.flip.side hk.flip hd he hg.flip ha ht.flip hu.flip hw
  refine (diag_gradient hk (smooth R (A*A) d)).trans ?_
  rw [smooth_flip (hc.mul_right hc),transpose_mul]
  linarith only [h₁,h₂]

end Sweep.Chain
