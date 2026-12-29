module

public import Sweep.PinFilm
public import Sweep.Bridge

/-! # Scale bound for the actual canonical trace before and after removing the mesh -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} {r w h : ℝ}


variable [NeZero L] [NeZero K] [Fintype τ] [DecidableEq τ]

def meshCost (cal : Calendar τ m d) (hL : 3 ≤ L) (hk : 2 ≤ K) (hp : L^3 ≤ K)
    (n : ℕ) (hr : 0 ≤ r) (hw : 0 ≤ w) (J : ℕ) (i : Axis) :=
  (fixedLaw K n m (L^3) 0 (cubic_positive (L := L) hr)
    (div_nonneg hw (by positivity : 0 ≤ ((n+1:ℕ):ℝ)))).unit.eval fun z =>
    if hz : canonW (L^3) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) z ≠ 0 then
      filmCost (registerFilm cal hk hL hp hz) J i
    else 0

theorem mesh_bound (cal : Calendar τ m d) (hL : 3 ≤ L) (hk : 2 ≤ K) (hp : L^3 ≤ K)
    (n : ℕ) (hr : 0 ≤ r) (hw : 0 ≤ w) {J : ℕ} (hj : L^3 ≤ 2^J) (i : Axis) :
    (L:ℝ)^2 * meshI L K hp n m 0 hr hw i ≤ meshCost cal hL hk hp n hr hw J i := by
  rw [meshI,actual,Weighted.joint_eval,← Weighted.eval_mul,meshCost]
  refine Weighted.eval_mono _ fun z hz => ?_
  have ht : canonW (L^3) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz).2
  rw [dite_eq_left ht,Weighted.positive_eval]
  exact film_bound (registerFilm cal hk hL hp ht) hj i

theorem actual_bound (cal : Calendar τ m d) (hL : 3 ≤ L) (hk : 2 ≤ K) (hp : L^3 ≤ K)
    {v g : ℝ} (hv : 0 ≤ v) (hg : 0 < g) {J : ℕ} (hj : L^3 ≤ 2^J) (i : Axis)
    (a : ℝ) (ha : a < (L:ℝ)^2 * Sweep.I v g i L) :
    ∀ᶠ n : ℕ in atTop, a < meshCost cal hL hk hp n (inv_nonneg.mpr hg.le)
      (div_nonneg (mul_nonneg hv hg.le) (by positivity : 0 ≤ ((m+1:ℕ):ℝ))) J i := by
  have hr := inv_nonneg.mpr hg.le
  have hw := div_nonneg (mul_nonneg hv hg.le) (by positivity : 0 ≤ ((m+1:ℕ):ℝ))
  have h := (meshI_limit hL hp m 0 hr hw i).const_mul ((L:ℝ)^2)
  rw [mul_div_cancel₀ _ (by positivity : ((m+1:ℕ):ℝ) ≠ 0),← Sweep.I_eq v hg] at h
  filter_upwards [h.eventually (lt_mem_nhds ha)] with n hn
  exact lt_of_lt_of_le hn (mesh_bound cal hL hk hp n hr hw hj i)

end Mott.Wind.Resolvent
