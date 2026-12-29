module

public import Sweep.ChainClock

/-! # Scale-by-scale decay on the full range of integer radii -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {Z : ℕ → ℝ} {a : ℝ} {B L r : ℕ}

theorem dilate (ha : 0 ≤ a) (hr : 1 < r) :
    a / (r:ℝ)^3 + (2*a / (((r+1)/2:ℕ):ℝ)^3) / 16 ≤ 2*a / (r:ℝ)^3 := by
  have hu : 0 < ((r+1)/2:ℕ) := by omega
  have hu' : (r:ℝ) ≤ 2 * (((r+1)/2:ℕ):ℝ) := by exact_mod_cast (show r ≤ 2*((r+1)/2) by omega)
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu' 3) ha
  have hr' : 0 < r := by omega
  field_simp
  linarith only [hh]

theorem cooling (hz : Antitone Z) (h0 : Z 0 ≤ 1) (hn : ∀ j, 0 ≤ Z j)
    (ha : 1 ≤ a) (hb : 1 ≤ B)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ L → ∀ j,
      Z j ≤ a / (r:ℝ)^3 + 4*B*(r:ℝ)^2 * (Z j - Z (j+1)))
    (hr : 1 ≤ r) (hl : r ≤ L) :
    Z (clock B r) ≤ 2 * a / (r:ℝ)^3 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases hr.eq_or_lt with hr|hr
    · subst r
      simp only [Nat.cast_one,one_pow,div_one]
      linarith only [hz (Nat.zero_le (clock B 1)),h0,ha]
    have hi := ih ((r+1)/2) (by omega) (by omega) (by omega)
    have ht : 0 < 64*B*r^2 := by positivity
    have ht' : 16*(4*B*(r:ℝ)^2) ≤ ((64*B*r^2:ℕ):ℝ) := by push_cast; linarith
    have hd := shrink hz (hh r hr.le hl) (by positivity) hn ht ht' (clock B ((r+1)/2))
    exact (hz (reach (B := B) hr)).trans (hd.trans ((add_le_add le_rfl
      (div_le_div_of_nonneg_right hi (by norm_num : (0:ℝ) ≤ 16))).trans (dilate (by linarith) hr)))

end Sweep.Chain
