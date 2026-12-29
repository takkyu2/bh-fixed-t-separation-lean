module

public import Sweep.ParcelPair

/-! # The route and all its costs for a single canonical mesh -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512

open BoxGrid Atlas Atlas.Stack Filter
set_option exponentiation.threshold 4096
variable {g v u x z H L N M m C k a d : ℕ} {ℓ : Layout H} {D ε r μ δ ν : ℝ}


variable (h : Climb ℓ g u z L) (f : ClimbExtra ℓ N M z D ε r)
include h f

omit h in
theorem upper_cube :
    ε^3 ≤ 1/2 := (pow_le_of_le_one f.grant.le (f.tiny.trans (by norm_num))
      (by decide : 3 ≠ 0)).trans (f.tiny.trans (by norm_num))

theorem price_at (hz : minSize g ≤ z) :
    ℓ.price (D*(L:ℝ)^2) (ε^3) ≤ 2*(1/(z:ℝ)^(10*expn g)) := by
  have ht : D*(L:ℝ)^2 ≤ (L:ℝ)^3 := by
    rw [pow_succ' (L:ℝ) 2]
    exact mul_le_mul_of_nonneg_right (f.cost.trans h.ratio) (sq_nonneg _)
  rw [Layout.price,two_mul]
  exact add_le_add (h.deep_root hz (pow_nonneg f.grant.le _) (upper_cube f)
    (mul_nonneg f.fee.le (sq_nonneg _)) ht) (h.deep_tax hz f.cost)

set_option maxHeartbeats 1500000 in
theorem route_exists {κ : ℕ} (s : TwinScale g u v) (hx : x = ℓ.b^v)
    (e : Prepared ℓ g x (κ+1) M C a μ ν ε) (hd : 2*(coefficient (κ+1) M C*μ) ≤ δ) :
    ∃ G : Route ℓ (204*u) (κ+1) M C (L^2) ε,
      Affordable G a (D*(L:ℝ)^2) δ ν := by
  have ha := s.top h hx e
  have hh := s.mid h hx e
  have hi := e.move s.split (le_refl x)
  have hxz := s.level h hx
  have ho := e.increase hxz
  have hw : (ℓ.resize s.split).b^(ℓ.resize s.split).d ≤ x^(40*(expn g*expn g)) := by
    rw [hx]; exact s.high_power ℓ
  have hk : 0 < L^2 := pow_pos (by exact_mod_cast (show (0:ℝ) < L from zero_lt_one.trans_le h.origin)) _
  have hε := pow_nonneg f.grant.le 3
  have hu := upper_cube f
  have hroom : z^(10*expn g) ≤ ℓ.sideAt (20*expn g*u) :=
    (Nat.pow_le_pow_right h.pos (show 10*expn g ≤ 20*expn g by omega)).trans
    ((ha.power _).symm.le.trans (Nat.le_mul_of_pos_left _ ℓ.width))
  refine ⟨⟨choosePlan g v x μ,choosePlan g u z μ,210*g*v,20*expn g*u,s.split,s.step,
    ha.tall,s.depth h,hh.inner_cut (pow_nonneg f.grant.le _) ((Climb.error_rate f).trans
      (by norm_num)) e.rare hw,hh.fit hi hk,ha.fit ho hk,hh.space (hh.lower_level s.low),
    ha.space hroom⟩,?_,?_,?_⟩
  · have hp := price_at h f ho.large
    have hs := hp.trans (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
      (pow_pos hh.realpos (10*expn g))
      (pow_le_pow_left₀ (Nat.cast_nonneg x) (Nat.cast_le.mpr hxz) _)) zero_le_two)
    have h₁ := hh.pay hi hε hu (hh.inner_root hε hu hw) hs
    have h₂ := ha.pay ho hε hu (h.deep_root ho.large hε hu zero_le_one (one_le_pow₀ h.origin)) hp
    rw [two_mul] at hd
    exact (add_le_add h₁ h₂).trans hd
  · have hl := (poly_at_height h.pos ha.amount (by decide : 2 ≤ 208)).trans h.low
    exact (hh.covered (((Nat.pow_le_pow_left hxz _).trans hl).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _))).trans e.all
  have hl := (poly_at_height h.pos ha.amount (by decide : 2 ≤ 208)).trans h.low
  exact (ha.covered (hl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))).trans ho.all

end Mott.Profile
