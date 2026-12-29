module

public import Sweep.BandSetup

/-! # The physical energy and the infrared bound hold for the very same records -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile.Setup
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas Schedule Marked
open Wind Wind.Resolvent Sweep.FilmEnergy
variable {v G : ℝ} (B : Setup v G)
include B
set_option exponentiation.threshold 200000


theorem factor :
    ∀ᶠ L : ℕ in atTop, ∀ K ≥ L^3, ∀ i e, ∀ᶠ n in atTop,
      |Window.multiplier e*(Sweep.I v G i L/L) - MeshLaw.measureMesh B.T B.E L K n (markRate L) i e / (L:ℝ)^3| ≤
        powerError L := by
  obtain ⟨a,ha⟩ := fold_branch B.T B.E B.mesh B.look B.extra B.rows B.options_le B.size B.sheet
    B.base B.unit B.strong B.cold B.repulsion rfl (Sweep.exchange_time v B.positive) B.tail B.mesh.time
  filter_upwards [ha,mark_growth a,eventually_ge_atTop 2] with L hl hu hL
  intro K hcap i e
  filter_upwards [hl _ hu.1 (marks_side _) K hcap i e] with n hn
  have h₀ : 0 < L := by omega
  have h₁ : 1 ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) hL
  have h₂ : 0 < marks L := lt_of_lt_of_le (pow_pos (by omega) _) hu.1
  unfold powerError
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr h₂ : (0:ℝ) < marks L)
  exact hn.trans ((le_inv_mul_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hu.2))

theorem infrared :
    ∃ a : ℕ, ∀ᶠ L : ℕ in atTop, ∀ t : ℕ, (Nat.log 2 L)^a ≤ t → t^1000 ≤ marks L →
      ∀ R : ℝ, (t:ℝ)^100000 ≤ R → R ≤ L → ∀ K ≥ L^3, ∀ᶠ n in atTop,
        MeshLaw.lowMesh B.T B.E L K n (markRate L) R / (L:ℝ)^3 * t ≤
          (Nat.log 2 L:ℝ)^a := by
  obtain ⟨a,ha⟩ := band_branch B.T B.E B.mesh B.look B.extra B.rows B.options_le B.size B.sheet
    B.base B.unit B.strong B.cold B.repulsion rfl (Sweep.exchange_time v B.positive)
  refine ⟨a,?_⟩
  filter_upwards [ha,mark_growth a] with L hl hu
  exact hl _ hu.1 (marks_side L)

end Mott.Profile.Setup
