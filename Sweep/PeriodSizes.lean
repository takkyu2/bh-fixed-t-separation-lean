module

public import Sweep.PeriodRead

/-! # Side lengths for auxiliary tori for changes of scale -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {L M m a C j k p : ℕ} {w : ℝ}

set_option exponentiation.threshold 5000000


theorem below_marks (h : j^2400 ≤ L) : j ≤ marks L := by
  apply Nat.le_floor
  apply le_of_pow_le_pow_left₀ (by decide : 2400 ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity), show (1/2400:ℝ)*(2400:ℕ) = 1 by norm_num,
    Real.rpow_one]
  exact_mod_cast h

theorem logSmall (a p : ℕ) : ∀ᶠ L : ℕ in atTop, ((Nat.log 2 L)^a)^p ≤ L := by
  filter_upwards [mark_growth (a*p),eventually_ge_atTop 2] with l h hl
  rw [← pow_mul]
  have h₁ : 1 ≤ Nat.log 2 l := Nat.le_log_of_pow_le (by decide) hl
  exact ((Nat.pow_le_pow_right h₁ (Nat.le_add_right _ 2)).trans h.1).trans
    ((Nat.le_self_pow (by decide : 2400 ≠ 0) _).trans (marks_side _))

structure Wide (a C m : ℕ) (w : ℝ) (p j : ℕ) : Prop where
  base : 5 ≤ j
  first : C ≤ j
  steps : m+1 ≤ j
  cost : reserveCost m (((m+1:ℕ):ℝ)*w) ≤ j
  film : margin m (((m+1:ℕ):ℝ)*w) ≤ j
  small : ∀ L ≥ j, ((Nat.log 2 L)^a)^p ≤ L

theorem wide_eventually (a C m : ℕ) (w : ℝ) (p : ℕ) :
    ∀ᶠ j : ℕ in atTop, Wide a C m w p j := by
  obtain ⟨j,hc⟩ := exists_nat_ge (reserveCost m (((m+1:ℕ):ℝ)*w))
  obtain ⟨l,hm⟩ := exists_nat_ge (margin m (((m+1:ℕ):ℝ)*w))
  obtain ⟨u,hu⟩ := eventually_atTop.1 (logSmall a p)
  filter_upwards [eventually_ge_atTop 5,eventually_ge_atTop C,eventually_ge_atTop (m+1),
    eventually_ge_atTop j,eventually_ge_atTop l,eventually_ge_atTop u] with t h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,hc.trans (Nat.cast_le.mpr h₄),hm.trans (Nat.cast_le.mpr h₅),
    fun L hL => hu L (h₆.trans hL)⟩

namespace Wide
variable (h : Wide a C m w p j)
include h

theorem increase (hk : j ≤ k) : Wide a C m w p k :=
  ⟨h.base.trans hk,h.first.trans hk,h.steps.trans hk,h.cost.trans (Nat.cast_le.mpr hk),
    h.film.trans (Nat.cast_le.mpr hk),fun L hL => h.small L (hk.trans hL)⟩

theorem pos : 0 < j := lt_of_lt_of_le (by decide : 0 < 5) h.base

theorem at_power (hp : p ≠ 0) : (Nat.log 2 (j^p))^a ≤ j := by
  exact le_of_pow_le_pow_left₀ hp (Nat.zero_le _) (h.small _ (Nat.le_self_pow hp _))

end Wide

end Mott.Scene
