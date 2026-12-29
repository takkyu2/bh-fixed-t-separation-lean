module

public import Sweep.SlotClosed

/-! # Removing the mesh at each fixed particle-count cutoff -/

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

variable {H₁ : ℕ} {r₀ ρ : ℝ}
open Wind Wind.Recorder

set_option maxHeartbeats 1500000 in
theorem below_limit {v g : ℝ}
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
    (hgap : GapSize u L m₁ F H₁ η r₀) (hcut : ρ*(L:ℝ)^3*m₁*r₀ ≤ 1/2)
    (ha : 1 ≤ a) (hj : Book.siteFactor m * a ≤ J)
    (hv : 1 ≤ v) (hg : 0 < g) (hr : r = g⁻¹) (hy : beta s' r = v*g)
    (i : Axis) :
    (L:ℝ)^2 * (Sweep.I v g i L - Sweep.macroI v g ρ i L) ≤
      2 * lowCost L H₁ u.W (3*v*(L:ℝ)^3) (48018 * (3*v*(L:ℝ)^3)) +
      defect ℓ ε L m J a := by
  have hk : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have ht₀ : w = v*g/((m+1:ℕ):ℝ) := by
    rw [eq_div_iff (by positivity),mul_comm,← hw'.length,hy]
  subst w r
  have hv' := lt_of_lt_of_le zero_lt_one hv
  have hr'₀ := inv_nonneg.mpr hg.le
  have hw'₀ := stepTime m hv' hg
  have h₀ := meshI_limit hL le_rfl m 0 hr'₀ hw'₀ i
  have h₁ := Recorder.mesh_limit Recorder.squares (sizeCut (L^3) ρ) hL le_rfl m 0 hr'₀ hw'₀ i
  rw [mul_div_cancel₀ _ (by positivity : ((m+1:ℕ):ℝ) ≠ 0),← Sweep.I_eq v hg] at h₀
  rw [mul_div_cancel₀ _ (by positivity : ((m+1:ℕ):ℝ) ≠ 0),← Sweep.macro_eq v ρ hg] at h₁
  refine le_of_tendsto ((h₀.sub h₁).const_mul ((L:ℝ)^2)) ?_
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop m,
    signal_estimate hL le_rfl m hv' hg i (fun _ => 1) (by simp),
    bond_estimate hL le_rfl m hv' hg] with n hn hm h₂ h₃
  exact (below_closed T E hw' hr' hL ht garden hz hu hext hb hh he hs hc hf hsz hrare had
    hgap hcut ha hj hk (by omega) hm hr'₀ hw'₀ i).trans (add_le_add
      (mul_le_mul_of_nonneg_left (lowCost_mono L H₁ u.W h₂ h₃) zero_le_two) le_rfl)

end MeshLaw
end Mott
