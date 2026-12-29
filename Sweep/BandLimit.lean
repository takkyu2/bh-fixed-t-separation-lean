module

public import Sweep.BandClosed

/-! # A uniform low-frequency estimate at each fixed box before taking the mesh limit -/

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

open Spatial Catalogue
variable {A : Bands}

set_option maxHeartbeats 1200000 in
theorem band_limit {v g : ℝ}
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
    (hsz : Book.GateSizes ℓ κ N M l J m₀ A.m L η)
    (hrare : Book.RareGates ℓ ε η L F) (had : Adequate u L A.Q A.m F η)
    (hA : A.Fits L) (hQ : A.Q = Book.gateCost ℓ κ N M l J) (hr₁ : η ≤ A.r)
    {I c : ℕ} (hi : A.radius ≤ I)
    (hl : largeEnough m (((m+1:ℕ):ℝ) * w) (rootVol L))
    (ha' : 0 < c) (hz' : Patch.width (2*I+1) ≤ L) (hb' : 2 * Patch.width (3*c+A.radius) ≤ L)
    (hs' : 6 * (c:ℝ) ≤ A.R)
    (ha : 1 ≤ a) (hj : Book.siteFactor m * a ≤ J)
    (hp₀ : L^3 ≤ K) (hk : 2 ≤ K)
    (hv : 1 ≤ v) (hg : 0 < g) (hr : r = g⁻¹) (hy : beta s' r = v*g) :
    ∀ᶠ n in atTop,
      bandMesh T E hp₀ hk hL n T.mesh.pos.le (show 0 ≤ w by linarith only [hw'.lower]) hA ≤
      A.fixedCost u L (48018 * (3*v*(L:ℝ)^3) / A.R) (48018 * (3*v*(L:ℝ)^3)) +
      26 * A.unitBill L m I c (v*g) + 48018 * defect ℓ ε L m J a := by
  have heq := hw'.length.symm.trans hy
  have ht₀ : w = v*g/((m+1:ℕ):ℝ) := by
    rw [eq_div_iff (by positivity),mul_comm,heq]
  subst w r
  have hv' := lt_of_lt_of_le zero_lt_one hv
  have hr'₀ := inv_nonneg.mpr hg.le
  have hw'₀ := stepTime m hv' hg
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop m,
    Bands.bond_low hL hp₀ m hv' hg hA.scale hA.scale_le,bond_estimate hL hp₀ m hv' hg]
    with n hn hm h₁ h₂
  have ht' := band_closed T E hw' hr' hL ht garden hz hu hext hb hh he hs hc hf
    hsz hrare had hA hQ hr₁ hi hl ha' hz' hb' hs' ha hj hp₀ hk (n := n) (by omega) hm hr'₀ hw'₀
  rw [heq] at ht'
  exact ht'.trans (add_le_add
    (add_le_add (Bands.fixed_mono hA.scale u L h₁ h₂) le_rfl) le_rfl)

end MeshLaw

end Mott
