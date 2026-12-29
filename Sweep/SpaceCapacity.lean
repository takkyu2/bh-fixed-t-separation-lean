module

public import Sweep.SpaceHill
public import Sweep.SpaceTruncate

/-! # Capacity of the Green superlevel connection -/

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
open Mott (separation sep_triangle sep_symm sep_self)
variable {R D : ℕ} {Y : Type} [Fintype Y] {p : Y → X} {a : Site L}

variable [DecidableEq X]

def lineCost (Q D : ℕ) := 120000002 * ((D:ℝ)+2)^2 * Q

theorem line_nonneg (Q D : ℕ) : 0 ≤ lineCost Q D := by unfold lineCost; positivity

theorem Compare.cone_cap (h : Compare K s b Q) (hk : Markov K) (hs : UnitRange K s)
    (hd : L ≤ 2^D) (hr : R ≤ separation (s x) (s y)) (n : ℕ) :
    R * cone (slow K) n y x ≤ lineCost Q D * ((1/(L:ℝ))^2 * n + 4) * n := by
  let w := cone (slow K) n y x
  have hw : 0 ≤ w := hk.slow_markov.cone_pos _ _ _
  have hp := line_nonneg Q D
  rcases hw.eq_or_lt with hz|hz
  · change R * w ≤ _
    rw [← hz,mul_zero]
    positivity
  have hx (i : Fin R) : ∃ z, separation (s y) (s z) = i.val ∧ w ≤ cone (slow K) n y z := by
    apply hk.slow_markov.level hs.lazy hz
    rw [show separation (s y) (s x) = separation (s x) (s y) from sep_symm _ _]
    exact i.isLt.le.trans hr
  choose p hp₁ hp₂ using hx
  have ha : Thin (s y) (s ∘ p) := by
    intro i j hij
    simp only [Function.comp_apply,hp₁] at hij
    exact Fin.ext hij
  have ht := h.line hk ha hd (clip (cone (slow K) n y) w)
  have hv (i : Fin R) : clip (cone (slow K) n y) w (p i) = w := min_eq_right (hp₂ i)
  simp only [hv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have hu := ht.trans (mul_le_mul_of_nonneg_left (hk.clip_screen n L y hw) hp)
  change R * w ≤ _
  apply le_of_mul_le_mul_right _ hz
  change R * w^2 ≤ lineCost Q D * (((1/(L:ℝ))^2 * n + 4) * n * w) at hu
  linarith only [hu]

end Sweep.Chain
