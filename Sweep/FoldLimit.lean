module

public import Sweep.FoldSignal

/-! # Approximation on every sufficiently fine mesh at fixed volume -/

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


def measureMesh (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m)
    (L K n : ℕ) (r₀ : ℝ) (i : Axis) (e : Option Bool) :=
  if hk : L^3 ≤ K ∧ 2 ≤ K ∧ 3 ≤ L ∧ 0 ≤ w ∧ 0 < r₀ ∧ r₀ ≤ 1/2 then
    letI : NeZero L := ⟨by omega⟩
    letI : NeZero K := ⟨by omega⟩
    markedMesh T E hk.1 hk.2.1 hk.2.2.1 n T.mesh.pos.le hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2 i e
  else 0

def energy (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m)
    (L n : ℕ) (r₀ : ℝ) (i : Axis) (e : Bool) :=
  measureMesh T E L (L^3) n r₀ i (some e)

set_option maxHeartbeats 1700000 in
theorem factor_limit {v g C₁ : ℝ}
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
    (hwin : Window.Range L H₁ (Book.gateCost ℓ κ N M l J) m₁)
    (htime : u.N ≤ u.n) (hF : F ≤ L^3) (hr₁ : η ≤ Window.coarse L H₁)
    (ha : 1 ≤ a) (hj : Book.siteFactor m * a ≤ J)
    (hv : 1 ≤ v) (hg : 0 < g) (hr : r = g⁻¹) (hy : beta s' r = v*g)
    (hc₁ : 0 ≤ C₁)
    (hg₁ : ∀ z : Site L, Tags.growth (labelledThermal L g⁻¹ (v*g)) z ≤ C₁)
    (hcap : L^3 ≤ K) (i : Axis) (he₁ : Sweep.total v g i L < 1) (e : Option Bool) :
    ∀ᶠ n in atTop,
      |Window.multiplier e*((L:ℝ)^2 * Sweep.I v g i L) - measureMesh T E L K n (Window.coarse L H₁) i e| ≤
        Window.remainder L (Book.gateCost ℓ κ N M l J) m₁ H₁ u
          ((L:ℝ)^2) (costV v C₁ * ((L:ℝ)^3)^2) (48018 * (3*v*(L:ℝ)^3))
          (48018^2 * (costV v C₁ * ((L:ℝ)^3)^2)) +
        3 * defect ℓ ε L m J a + 1 := by
  have hk : 2 ≤ K := by have := Nat.pow_le_pow_left hL 3; omega
  have ht₀ : w = v*g/((m+1:ℕ):ℝ) := by
    rw [eq_div_iff (by positivity),mul_comm,← hw'.length,hy]
  subst w r
  have hv' := lt_of_lt_of_le zero_lt_one hv
  have hr'₀ := inv_nonneg.mpr hg.le
  have hw'₀ := stepTime m hv' hg
  have h₀ := meshI_limit hL hcap m 0 hr'₀ hw'₀ i
  rw [mul_div_cancel₀ _ (by positivity : ((m+1:ℕ):ℝ) ≠ 0),← Sweep.I_eq v hg] at h₀
  have h₁ := constant_signal hL hcap m hv' hg i
  have h₂ : (L:ℝ)^2 * Sweep.total v g i L < (L:ℝ)^2 := mul_lt_of_lt_one_right (by positivity) he₁
  have h₃ := Metric.tendsto_nhds.mp ((h₀.const_mul ((L:ℝ)^2)).const_mul (Window.multiplier e)) 1 one_pos
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop m,h₁.eventually (gt_mem_nhds h₂),
    bond_estimate hL hcap m hv' hg,
    eventual_fourth hL hcap m hv hg hc₁ hg₁ i (fun _ => 1) (by simp),
    eventual_bond hL hcap m hv hg hc₁ hg₁,h₃] with n hn hm hx hy₀ h₄ h₅ h₆
  have hs₀ := factor_closed T E hw' hr' hL ht garden hz hu hext hb hh he hs hc hf hsz hrare had
    hwin htime hF hr₁ ha hj hcap hk (by omega) hm hr'₀ hw'₀ i e
  have ht₁ := Window.remainder_mono L (Book.gateCost ℓ κ N M l J) m₁ H₁ u
    (le_of_lt (Set.mem_Iio.mp hx)) h₄ hy₀ h₅
  rw [measureMesh,dite_eq_left ⟨hcap,hk,hL,hw'₀,hwin.pins_pos,hwin.pins_small⟩]
  rw [dist_comm,Real.dist_eq] at h₆
  rw [add_comm _ (1:ℝ)]
  exact (abs_sub_le _ _ _).trans (add_le_add h₆.le (hs₀.trans (add_le_add ht₁ le_rfl)))

end MeshLaw
end Mott
