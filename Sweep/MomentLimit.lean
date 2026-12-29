module

public import Sweep.MomentClosed

/-! # Eliminating the mesh in the squared individual winding -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512


variable {E U Ω : Type} {n m k L : ℕ}

variable {τ : Type} {p d K : ℕ} [NeZero K]

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable [NeZero L] [NeZero (3*H)]

open Atlas
variable {r h w : ℝ} {ℓ : Layout H}
open Calendar
variable {Q V : ℕ} {s q D : ℝ}
  {T : Timing s r q V Q b d m w}


variable {u : Wind.Resolvent.Cutoffs} {l₀ l J F m₀ m₁ : ℕ} {η D₀ : ℝ}


variable {κ : ℕ}
open Cylinder
open scoped Fin.NatCast


open Wind.Resolvent Stack Short
namespace MeshLaw
open Wind.Twin Wind.Full

set_option maxHeartbeats 1500000 in
theorem moment_limit {v g C₁ : ℝ}
    {s' : ℝ} (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m)
    (hw' : MeshSize s' r w m) (hr' : boosted r ≤ strength) (hL : 3 ≤ L)
    (ht : κ+1 ≤ ℓ.b^ℓ.n)
    (garden : Garden H L) (hz : ℓ.zoned L)
    (hu : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q)
    (hb : 2*(C+S) ≤ M)
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hc : Costs ℓ M C S ε)
    (hf : Stack.roomy ℓ (κ+1) M (week (κ+1) N M * F))
    (hsz : Book.GateSizes ℓ κ N M l J m₀ m₁ L η)
    (hrare : Book.RareGates ℓ ε η L F) (had : Adequate u L (Book.gateCost ℓ κ N M l J) m₁ F η)
    (ha : 1 ≤ a) (hj : Book.siteFactor m * a ≤ J)
    (hv : 1 ≤ v) (hg : 0 < g) (hr : r = g⁻¹) (hy : beta s' r = v*g)
    (hc₁ : 0 ≤ C₁)
    (hg₁ : ∀ z : Site L, Tags.growth (labelledThermal L g⁻¹ (v*g)) z ≤ C₁)
    (i : Axis) :
    ((L:ℝ)^2)^2 * Sweep.I2 v g i L ≤
      fourthCost L u.W (costV v C₁ * ((L:ℝ)^3)^2) (48018^2 * (costV v C₁ * ((L:ℝ)^3)^2)) +
      defect ℓ ε L m J a := by
  have hk : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have ht₀ : w = v*g/((m+1:ℕ):ℝ) := by
    rw [eq_div_iff (by positivity),mul_comm,← hw'.length,hy]
  subst w r
  have hv' := lt_of_lt_of_le zero_lt_one hv
  have hr'₀ := inv_nonneg.mpr hg.le
  have hw'₀ := stepTime m hv' hg
  refine le_of_tendsto ((Sweep.I2_limit hL le_rfl m hv' hg i).const_mul (((L:ℝ)^2)^2)) ?_
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop m,
    eventual_fourth hL le_rfl m hv hg hc₁ hg₁ i (fun _ => 1) (by simp),
    eventual_bond hL le_rfl m hv hg hc₁ hg₁] with n hn hm h₁ h₂
  exact (moment_closed T E hw' hr' hL ht garden hz hu hext hb hh he hs hc hf hsz hrare had ha hj
    hk (by omega) hm hr'₀ hw'₀ i).trans (add_le_add (fourthCost_mono L u.W h₁ h₂) le_rfl)

end MeshLaw
end Mott
