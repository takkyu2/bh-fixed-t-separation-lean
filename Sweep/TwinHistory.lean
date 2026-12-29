module

public import Sweep.TwinControl
public import Sweep.Bridge

/-! # Second moment of the physical self winding -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

/-- Second moment of the sum of the squared individual winding numbers. -/
def I2 (v g : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h * (∑ C ∈ cycles h.1, (WC h.2.2 i C : ℝ)^2)^2

open Mott.Wind Mott.Wind.Twin

set_option maxHeartbeats 600000 in
theorem I2_sum (hL : 3 ≤ L) (v : ℝ) (hg : 0 < g) (i : Axis) :
    HasSum (fun n => ∑ h : History L n,
      mass v g h * (∑ C ∈ cycles h.1, (WC h.2.2 i C : ℝ)^2)^2)
        (expectation L false (Mott.Wind.seam i) g⁻¹ (v*g)) := by
  simp_rw [mass_eq v hg]
  exact self_square hL _ _ i

theorem I2_limit (hL : 3 ≤ L) {K : ℕ} (hp : L^3 ≤ K) (m : ℕ)
    (hv : 0 < v) (hg : 0 < g) (i : Axis) :
    Tendsto (fun n => reading false (Mott.Wind.seam i) hp n m (inv_nonneg.mpr hg.le)
        (Full.stepTime m hv hg)) atTop (𝓝 (I2 v g i L)) := by
  rw [I2,(I2_sum hL v hg i).tsum_eq]
  have ht := refinement hL false _ (seam_diag i) hp m (inv_nonneg.mpr hg.le)
    (Full.stepTime m hv hg)
  rw [mul_div_cancel₀ _ (by positivity : ((m+1:ℕ):ℝ) ≠ 0)] at ht
  exact ht

end Sweep
