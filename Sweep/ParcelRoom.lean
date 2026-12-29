module

public import Sweep.ParcelPrice
public import Sweep.TicketPrior

/-! # A growing test side inside the same canonical box -/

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


theorem small_room (e : ClimbExtra ℓ N M z D ε r)
    (ht : 0 < t) (hu : t ≤ 1/(z:ℝ)^1024) (hs : 1 ≤ t*J)
    (ha : a ≤ z) (hd : 1/(z:ℝ) ≤ δ) :
    Nonempty (Mott.Room (Fintype.card (ℓ.Index (204*u))) (L^3) J (6*ℓ.sideAt (204*u))
      (ℓ.sideAt (204*u)^3) (L^2) (2*a) t r 1 δ) := by
  have hp : 0 < L := by exact_mod_cast (show (0:ℝ) < L from zero_lt_one.trans_le h.origin)
  obtain ⟨T⟩ := (h.insert e).room ht hu hs (one_le_pow₀ h.one)
    (pow_pos hp 2) (h.strength_price ha)
  have hn : (Fintype.card (ℓ.Index (212*u)):ℝ) ≤ Fintype.card (ℓ.Index (204*u)) := by
    apply Nat.cast_le.mpr
    unfold Layout.Index
    rw [site_card,site_card]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right ℓ.base_pos (by omega)) _
  have hm : ℓ.sideAt (204*u) ≤ ℓ.sideAt (212*u) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ℓ.base_pos (by omega))
  have hw : 1/(z:ℝ)^30 ≤ δ :=
    (div_le_div_of_nonneg_left zero_le_one h.realpos
      (le_self_pow₀ h.one (by decide : 30 ≠ 0))).trans hd
  exact ⟨T.c,T.H,T.rate,T.width,T.jam,T.fits,
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.pow_le_pow_left hm 3)) (by positivity)).trans T.sites,
    T.price,T.cut,T.pos.trans hw,T.spread.trans
      (mul_le_mul (pow_le_pow_left₀ T.pos hw _) hn (by positivity) (by positivity)),
    T.cost.trans (mul_le_mul hw hn (by positivity) (T.pos.trans hw))⟩

theorem orbit_room :
    204*u < ℓ.d ∧ ℓ.sideAt (204*u)*z ≤ L := by
  refine ⟨lt_of_lt_of_le (by have := h.start; omega : 204*u < 212*u) h.cutoff,?_⟩
  have he : z^206 ≤ L := by exact_mod_cast h.subvolume (show 206 ≤ 10000+1000*g by omega)
  have hh : ℓ.sideAt (204*u) ≤ z^205 := by have := h.length; omega
  exact (Nat.mul_le_mul_right z hh).trans he

end Mott.Atlas.Climb
