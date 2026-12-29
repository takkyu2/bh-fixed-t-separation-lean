module

public import Sweep.ParcelFee

/-! # Arbitrary fixed powers of the logarithmic scale in the outer box -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Atlas.Climb
set_option synthInstance.maxSize 512


open BoxGrid Filter
variable {g u z H L N M J a : ℕ} {ℓ : Layout H} {D ε r t δ : ℝ}
set_option exponentiation.threshold 5000
variable (h : Climb ℓ g u z L)
include h


open Mott.Profile

theorem long_polynomial {e : ℕ} (he : e ≤ z) :
    (z:ℝ)^e ≤ L := by
  exact_mod_cast (poly_at_height h.pos he (by decide : 2 ≤ 208)).trans h.low

theorem supports (hsz : minSize g ≤ z) : Tower ℓ g u z := by
  refine ⟨h.radix,h.start,h.level,h.depth,?_,h.pad,hsz,h.side⟩
  have he : z^(20*expn g+4) ≤ L := (poly_at_height h.pos
    (by unfold minSize at hsz; omega) (by decide : 2 ≤ 208)).trans h.low
  have hw : ℓ.b ≤ z := by rw [h.level]; exact Nat.le_self_pow (by have := h.start; omega) _
  have hs : 6 ≤ z := by have := h.ten; omega
  by_contra! ht
  have hn : ℓ.b^ℓ.d ≤ z^(20*expn g) :=
    (Nat.pow_le_pow_right ℓ.base_pos ht.le).trans_eq (h.power _)
  have ha : z^(20*expn g+4) ≤ z^(20*expn g+3) := calc
    _ ≤ 6*ℓ.b*(H*ℓ.b^ℓ.d) := he.trans h.wide
    _ ≤ z*z*(z*z^(20*expn g)) := by have := h.side; gcongr
    _ = _ := by ring
  exact (not_le.mpr (pow_lt_pow_right₀ (show 1 < z by omega) (by omega))) ha

theorem deep_root (hsz : minSize g ≤ z) {a : ℝ} (ha : 0 ≤ a) (hh : a ≤ 1/2) (hd : 0 ≤ D) (ht : D ≤ (L:ℝ)^3) :
    upperLoss ℓ.b ℓ.d ℓ.n D a ≤ 1/(z:ℝ)^(10*expn g) := by
  have hp := h.realpos
  have hl := h.origin
  have ho : 0 < (L:ℝ) := zero_lt_one.trans_le hl
  have he : (L:ℝ)^12 ≤ 2^(2^ℓ.n) := by
    rw [show 2^ℓ.n = z^210 from h.cap]
    exact_mod_cast h.high
  have hs : ((↑((ℓ.b^(ℓ.d-ℓ.n))^3:ℕ)):ℝ) ≤ (L:ℝ)^3 := by
    refine le_trans ?_ h.volume
    rw [Layout.space,Nat.cast_pow]
    apply pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr _) _
    exact (Nat.pow_le_pow_right ℓ.base_pos (Nat.sub_le _ _)).trans
      (Nat.le_mul_of_pos_left _ ℓ.width)
  have hm : 1/(L:ℝ)^6 ≤ 1/(z:ℝ)^(10*expn g) :=
    one_div_le_one_div_of_le (by positivity) ((h.long_polynomial (by unfold minSize at hsz; omega : 10*expn g ≤ z)).trans
      (by simpa using pow_le_pow_right₀ hl (show 1 ≤ 6 by decide)))
  unfold upperLoss
  rw [← mul_assoc]
  exact (small_mul hl (by positivity) ((mul_le_mul hs ht hd (by positivity)).trans_eq
    (pow_add _ 3 3).symm) (halve_pow ha hh (by positivity) he)
    (by decide : (3+3)+6 ≤ 12)).trans hm

theorem deep_tax (hsz : minSize g ≤ z) (hd : D ≤ z) :
    ℓ.n * ℓ.tax (D*(L:ℝ)^2) ≤ 1/(z:ℝ)^(10*expn g) := by
  have hb := ℓ.base_pos
  have hp := h.realpos
  have hl := h.origin
  have hL := zero_lt_one.trans_le hl
  have hn : (ℓ.n:ℝ) ≤ (z:ℝ)^210 := by
    exact_mod_cast (below_binary ℓ.n).trans_eq h.cap
  rw [Layout.tax,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (z:ℝ)^(4+630*g))
  refine le_trans ?_ h.denominator
  have he : (2:ℝ) ≤ z := by linarith only [h.large]
  calc
    _ ≤ (z:ℝ)^(4+630*g) * (z^210 * (z * (z * (L:ℝ)^2)) * z^(10*expn g)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity))
          zero_le_two) (Nat.cast_nonneg _)) (by positivity)) (by positivity) |>.trans
        (by gcongr)
    _ = (z:ℝ)^(216+630*g+10*expn g) * (L:ℝ)^2 := by ring
    _ ≤ L*(L:ℝ)^2 := mul_le_mul_of_nonneg_right (h.long_polynomial (by unfold minSize at hsz; omega)) (by positivity)
    _ = _ := by ring

end Mott.Atlas.Climb
