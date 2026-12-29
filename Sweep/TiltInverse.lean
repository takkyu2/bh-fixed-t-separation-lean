module

public import Sweep.MeanSlope

/-! # A uniform inverse estimate for the centering chemical potential -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

open Catalogue
variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {t h h' : ℝ} {G : Vicinity S}
  {p : Film S K n m} {D : Finset (Cell S m)} {x : Cell S m} {r : Cell S m → ℝ}
  {R ε : ℝ}

theorem Dilute.mean_inc (H : Dilute G K n m B t) (hh : |h| ≤ 1/8) (hk : |h'| ≤ 1/8)
    (hlt : h < h') :
    Fintype.card S * compression m (elapsed n m t) * (h'-h) ≤
      chargeMean G K n m B t h' - chargeMean G K n m B t h := by
  let f := chargeMean G K n m B t
  have hc : Continuous f := H.continuous_mean
  obtain ⟨b,hb,he⟩ := exists_deriv_eq_slope f hlt hc.continuousOn
    (fun y _ => (H.mean_deriv y).differentiableAt.differentiableWithinAt)
  have hp : |b| ≤ 1/8 := abs_le.mpr
    ⟨(abs_le.mp hh).1.trans hb.1.le,hb.2.le.trans (abs_le.mp hk).2⟩
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mp ((H.mean_deriv_ge hp).trans_eq he)

theorem Dilute.mean_inverse (H : Dilute G K n m B t) (hh : |h| ≤ 1/8) (hk : |h'| ≤ 1/8) :
    Fintype.card S * compression m (elapsed n m t) * |h-h'| ≤
      |chargeMean G K n m B t h - chargeMean G K n m B t h'| := by
  rcases lt_trichotomy h h' with hlt|rfl|hgt
  · rw [abs_sub_comm,abs_sub_comm (chargeMean G K n m B t h),abs_of_pos (sub_pos.mpr hlt)]
    exact (H.mean_inc hh hk hlt).trans (le_abs_self _)
  · simp
  rw [abs_of_pos (sub_pos.mpr hgt)]
  exact (H.mean_inc hk hh hgt).trans (le_abs_self _)

end Mott

