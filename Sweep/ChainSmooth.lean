module

public import Sweep.ChainProject

/-! # Smoothing the centered resolvent once on each side -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

def Uniform (A : Matrix X X ℝ) (w : ℝ) :=
  (∀ x, square (fun y => A x y) ≤ w) ∧ (∀ y, square (fun x => A x y) ≤ w)

theorem Uniform.flip (h : Uniform A w) : Uniform Aᵀ w := ⟨h.2,h.1⟩

variable [DecidableEq X]

theorem Renew.smoothing (h : Renew d K R) (hk : Markov K) (hd : 1/2 ≤ d)
    (he : d < 1) (hg : Gap K a) (ha : 0 ≤ a) (ht : Markov A) (hu : Uniform A w)
    (y : X) :
    energy K (fun x => smooth R A d x y) ≤ 16 * a * w :=
  ((h.tilt hk he A y).bound hk hd he hg ha (project_mean ht y)).trans
    (mul_le_mul_of_nonneg_left ((project_square ht y).trans (hu.2 y)) (by positivity))

theorem Renew.square (h : Renew d K R) (hk : Markov K) (hd : 1/2 ≤ d)
    (he : d < 1) (hg : Gap K a) (ha : 0 ≤ a) (ht : Markov A) (hu : Uniform A w)
    (y : X) :
    Chain.square (fun x => smooth R A d x y) ≤ 16 * a^2 * w := by
  have hz := (mul_eq_zero.mp (((h.tilt hk he A y).mean hk).trans
    (project_mean ht y))).resolve_left (sub_pos.mpr he).ne'
  exact (hg _ hz).trans ((mul_le_mul_of_nonneg_left
    (h.smoothing hk hd he hg ha ht hu y) ha).trans_eq (by ring))

theorem Renew.point (h : Renew d K R) (hk : Markov K) (hd : 1/2 ≤ d)
    (he : d < 1) (hg : Gap K a) (ha : 0 ≤ a) (ht : Markov A) (hu : Uniform A w)
    (hc : Commute R A) (x y : X) :
    |smooth R (A*A) d x y| ≤ 4*a*w := by
  rw [smooth_add ht,Matrix.mul_apply]
  have hp := sum_mul_sq_le_sq_mul_sq univ (fun z => smooth R A d x z) (fun z => A z y)
  have hh := h.flip.square hk.flip hd he hg.flip ha ht.flip hu.flip x
  rw [← smooth_flip hc] at hh
  have hw := (square_pos _).trans (hu.2 y)
  have hz := mul_le_mul hh (hu.2 y) (square_pos _) (by positivity)
  simp only [Chain.square,transpose_apply] at hz
  exact le_of_sq_le_sq ((by rw [sq_abs]; exact hp.trans (hz.trans_eq (by ring)))) (by positivity)

end Sweep.Chain
