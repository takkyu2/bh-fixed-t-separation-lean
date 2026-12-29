module

public import Sweep.ParcelFee

/-! # Controlling the pruned tree on a scale smaller than the global pin budget -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512

open BoxGrid Atlas Atlas.Stack Filter
set_option exponentiation.threshold 4096
variable {g v u x z H L N M m C k a d : ℕ} {ℓ : Layout H} {D ε r μ δ ν : ℝ}

namespace Tower
variable (h : Tower ℓ g v x)
include h


theorem inner_root {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2)
    (hd : ℓ.b^ℓ.d ≤ x^(40*(expn g*expn g))) :
    upperLoss ℓ.b ℓ.d ℓ.n 1 t ≤ 1/(x:ℝ)^(10*expn g) := by
  have hx := h.realpos
  have hl : ((↑((ℓ.b^(ℓ.d-ℓ.n))^3:ℕ)):ℝ) ≤ (x:ℝ)^(120*(expn g*expn g)) := by
    have hs := (Nat.pow_le_pow_right ℓ.base_pos (Nat.sub_le ℓ.d ℓ.n)).trans hd
    have he := Nat.pow_le_pow_left hs 3
    rw [← pow_mul x,show 40*(expn g*expn g)*3 = 120*(expn g*expn g) by ring] at he
    exact_mod_cast he
  have hh : 120*(expn g*expn g)+10*expn g ≤ x := by
    have := h.floor
    unfold minSize at this; omega
  rw [upperLoss,one_mul,show 2^ℓ.n = x^210 from h.cap]
  exact small_mul h.one (Nat.cast_nonneg _) hl
    (halve_pow ht hu (by positivity : (0:ℝ) < (x:ℝ)^(120*(expn g*expn g)+10*expn g))
      (by exact_mod_cast poly_at_height h.pos hh (by decide : 2 ≤ 210))) le_rfl

theorem inner_cut {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) (hl : 1/(x:ℝ) ≤ t)
    (hd : ℓ.b^ℓ.d ≤ x^(40*(expn g*expn g))) :
    upperLoss ℓ.b ℓ.d ℓ.n 1 t ≤ t := by
  have hh := small_weaken h.one (show 1 ≤ 10*expn g by have := h.ten; omega)
  rw [pow_one] at hh
  exact (h.inner_root ht hu hd).trans (hh.trans hl)

theorem lower_level (hw : expn g*v ≤ u) :
    x^(10*expn g) ≤ ℓ.sideAt (204*u) := by
  rw [← h.power,Layout.sideAt]
  refine (Nat.pow_le_pow_right ℓ.base_pos ?_).trans (Nat.le_mul_of_pos_left _ ℓ.width)
  rw [Nat.mul_assoc]
  omega

end Tower

end Mott.Profile
