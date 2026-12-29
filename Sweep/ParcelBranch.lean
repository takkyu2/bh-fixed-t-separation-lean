module

public import Sweep.ParcelPeriod
public import Sweep.TicketBranch

/-! # Growing tilings yield the reverse inequality for every sufficiently large box -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas Schedule Marked

set_option exponentiation.threshold 200000

open Wind
variable {L J n m H M N C S g u z R b d k₀ j V Q κ l₀ : ℕ} {ℓ : Layout H}
    {h t r w s ε θ q : ℝ}


set_option maxHeartbeats 1800000 in
theorem parcel_branch {s' : ℝ} {η b₀ : ℝ} {C₀ : ℕ}
    (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hm : MeshSize s' r w m)
    (ho : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q) (hrows : 2*(C+S) ≤ M)
    (hopt : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (hj : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hf : Base ℓ g M C S ε) (hr : r ≤ 1)
    (hη : 0 < η) (hC : 0 < C₀) (hb₀ : 0 ≤ b₀) (k : ℕ) :
    ∀ᶠ L : ℕ in atTop, thermal_lower L C₀ k ℓ.b r (beta s' r) b₀ η := by
  have hp := T.mesh.pos
  have hd := mul_pos zero_lt_two Catalogue.comparison_pos
  have ha : RateOK r w := Or.inl (hm.small.trans (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [hm.upper])) (by norm_num)))
  obtain ⟨Z₀,h₀⟩ := threshold ℓ g κ M C₀ k hη hf.grant
  obtain ⟨Z₁,h₁⟩ := Tags.regular_tail m k hp.le ha hm.lower hη
  filter_upwards [hf.growing (Z₀+Z₁) hd hp hr,
    eventually_ge_atTop 3,eventually_ge_atTop (3*H),eventually_ge_atTop (2*k),
    h₁] with L hbox hL hH hlong hfit
  obtain ⟨u,Z,d',hh,hc,hx⟩ := hbox
  let : NeZero (3*H) := ⟨(Nat.mul_pos (by decide) ℓ.width).ne'⟩
  let : NeZero L := ⟨(lt_of_lt_of_le (by decide : 0 < 3) hL).ne'⟩
  have hz : Z₀+Z₁ ≤ Z := by have := hx.rows; omega
  have hw : Z₁ ≤ (ℓ.resize hh).sideAt (204*u) := by
    rw [hc.extent]
    exact le_trans (by omega : Z₁ ≤ Z) ((Nat.le_self_pow (by decide : 204 ≠ 0) Z).trans
      (Nat.le_mul_of_pos_left _ ℓ.width))
  have he := (weaken_extra hx).resize hh
  obtain ⟨hκ,hk,hδ,G,hG⟩ := h₀ hc he (by omega)
  exact parcel_budget T E hm hL ⟨ℓ.width,hH⟩ (zone_of_size rfl hc.short)
    (outlook_resize ho hh) hext hrows hopt hj (hs.resize hh) (hf.costs hh hc hx)
    hc he hκ hk hδ G hG (fun P => hfit _ P (zone_of_size rfl hc.short) hw)
    hb₀ hC (hlong.trans (Nat.le_mul_self L |>.trans_eq (sq L).symm))

end Mott.Profile
