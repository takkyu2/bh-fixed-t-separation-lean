module

public import Sweep.ParcelLimit

/-! # Removing all auxiliary cutoffs after the volume limit -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open Mott.Profile

theorem rank_fee (b C : ℕ) (y : ℝ) :
    totalFee b C y 0 0 (y-y) =
      (2 * (travelCost b * (4 * (3 * (50 * (2*33) + 2*33)))) + 2*y*33) * (1/(C:ℝ)) := by
  unfold totalFee invoice leak Mott.Marked.outlay
  ring

theorem remove_parcels {b : ℕ} {y p : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ C : ℕ, 0 < C → y^2 ≤ 2*p + totalFee b C y δ δ (y-y)) :
    y^2/2 ≤ p := by
  let A := 2 * (travelCost b * (4 * (3 * (50 * (2*33) + 2*33)))) + 2*y*33
  have hh (C : ℕ) (hC : 0 < C) : y^2 ≤ 2*p + A * (1/(C:ℝ)) := by
    have ht : Continuous (fun δ => 2*p + totalFee b C y δ δ (y-y)) := by
      unfold totalFee invoice leak Mott.Marked.outlay
      fun_prop
    have he : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
    have h₀ := ge_of_tendsto ht.continuousWithinAt.tendsto
      (he.mono fun δ hδ => h δ hδ C hC)
    rw [rank_fee] at h₀
    exact h₀
  have hv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using! (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hx := ge_of_tendsto ((hv.const_mul A).const_add (2*p)) ((eventually_gt_atTop 0).mono hh)
  linarith only [hx]

theorem half_below (hv : 1 ≤ v) (hg : 10^19 ≤ g)
    (ht : Tendsto (fun L => tail v g (L^2) L) atTop (𝓝 (θminus v g)))
    {b : ℕ} (h : ∀ δ : ℝ, 0 < δ → ∀ C : ℕ, 0 < C →
      ∀ k : ℕ, ∀ᶠ L : ℕ in atTop, thermal_lower L C k b g⁻¹
        (Mott.beta (2*v/g) g⁻¹) (θminus v g) δ) :
    (θminus v g)^2/2 ≤ Pminus v g := by
  obtain ⟨⟨f,hf,hw⟩,_⟩ := ordinary_limits hv hg
  apply remove_parcels (b := b)
  intro δ hδ C hC
  have hu := (fee_continuous b C (θminus v g) δ).continuousAt.tendsto.comp
    (hw.sub_const (θminus v g))
  exact ge_of_tendsto (hu.const_add (2*Pminus v g)) (Eventually.of_forall fun k =>
    parcel_after_volume (by linarith) (by linarith) ht (hf k) (h δ hδ C hC k))

end Sweep
