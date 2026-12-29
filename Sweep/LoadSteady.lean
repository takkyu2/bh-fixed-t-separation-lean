module

public import Sweep.LoadAverage

/-! # Uniform spatial concentration of the true occupation on the canonical mesh -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε b : ℝ}
  {x y : Site L}

open Profile
variable {z η c : ℝ}

abbrev LocalStat := (L : ℕ) → Tip (Site L) (L^3) → Site L → ℝ

def steady (m : ℕ) (r w : ℝ) (F : LocalStat) :=
  ∀ z : ℝ, 0 < z → ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℕ in atTop,
    ∀ {n : ℕ} {b : ℝ} (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) b (w/((n+1:ℕ):ℝ)))
      (A : Weighted (Site L)), A.total = 1 → sparse A η → quiet P.law A (F L) z

def occupancy : LocalStat := fun _ q x => (number q.1 x:ℝ)

theorem pop_price (m : ℕ) (β : ℝ) (hz : 0 < z) :
    ∃ c : ℝ, 0 < c ∧ ∃ R : ℕ, ∃ η : ℝ, 0 < η ∧
      (c^2 * mismatch m 0 0 β (Real.exp (-(R:ℝ))) + 27/c * (2 * popCost (compareCost m β))) +
        (c^2 * compareCost m β)*(η * (width (2*R+1):ℝ)^3) ≤ z := by
  have hh : Tendsto (fun c : ℝ => 27/c * (2 * popCost (compareCost m β))) atTop (𝓝 0) := by
    simpa only [id_eq, zero_mul] using (tendsto_id.const_div_atTop (27:ℝ)).mul_const
      (2 * popCost (compareCost m β))
  obtain ⟨c,hc,he⟩ := ((eventually_gt_atTop (0:ℝ)).and (hh.eventually (gt_mem_nhds hz))).exists
  let f := fun e => c^2 * mismatch m 0 0 β e + 27/c * (2 * popCost (compareCost m β))
  have hf : Continuous f := by unfold f mismatch; fun_prop
  have hw : f 0 < z := by simpa [f,mismatch] using he
  obtain ⟨R,hR⟩ := ((hf.continuousAt.tendsto.comp radius_decay).eventually (gt_mem_nhds hw)).exists
  let g := fun e => f (Real.exp (-(R:ℝ))) + c^2 * compareCost m β * (e * (width (2*R+1):ℝ)^3)
  have hg : Continuous g := by unfold g; fun_prop
  have ht : g 0 < z := by simpa only [g,zero_mul,mul_zero,add_zero,Function.comp_apply] using hR
  obtain ⟨η,hη,hu⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
    ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds ht))).exists
  exact ⟨c,hc,R,η,hη,le_of_lt hu⟩

set_option maxHeartbeats 650000 in
theorem steady_stock (m : ℕ) (hr : 0 ≤ r) (ha : RateOK r w) (hw : 512 ≤ w) :
    steady m r w occupancy := by
  intro z hz
  let β := ((m+1:ℕ):ℝ)*w
  obtain ⟨c,hc,R,η,hη,hh⟩ := pop_price m β hz
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_ge_atTop (width (2*R+1)),sized_tail m β (Real.exp_pos (-(R:ℝ)))]
    with L hL hs
  have hl : 3 ≤ L := by unfold width at hL; omega
  have hK : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hl 3; omega
  let : NeZero L := ⟨by omega⟩
  intro n b P A hA hη'
  have H : Dilute (cubicGraph L) (L^3) n m (cubicRates L r) (w/((n+1:ℕ):ℝ)) :=
    cubic_dilute_of_rate hl hr ha hw
  obtain ⟨h,hh',h₀⟩ := H.center hK
  refine quiet.increase (quiet_of_corr hA hη' hL hη.le
    (mul_nonneg (sq_nonneg _) (compareCost_pos m β).le) ?_) hh
  intro x y
  unfold occupancy
  rw [Profile.site_one P x,Profile.site_one P y,one_mul]
  exact occupation_pair P H hh' h₀ le_rfl le_rfl hs hc (by unfold width at *; omega) x y

end Mott.Tags
