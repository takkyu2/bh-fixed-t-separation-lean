module

public import Sweep.BandResult
public import Sweep.BeadBranch

/-! # One marking scale controls the deviation and every fixed signed moment -/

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


omit B in
theorem logarithm : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop (2^m : ℕ)] with L hL using Nat.le_log_of_pow_le (by decide) hL

def beadSlack (L : ℕ) := powerError L + 3*(Nat.log 2 L:ℝ)⁻¹

omit B in
theorem slack_zero : Tendsto beadSlack atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℕ => (Nat.log 2 L:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp logarithm
  have ht := powerError_zero.add (h.inv_tendsto_atTop.const_mul 3)
  rw [mul_zero,add_zero] at ht
  exact ht

omit B in
theorem bead_rate (e a : ℕ) :
    ∀ᶠ L in atTop, Bead.overhead L e * ((Nat.log 2 L:ℝ)^a / marks L) ≤ powerError L := by
  have hm : Moderate (fun z => Lace.toll e ((z:ℝ)^2) * (z:ℝ)^a) := by
    unfold Lace.toll
    repeat' first | apply Moderate.const | apply Moderate.linear | apply Moderate.power |
      apply Moderate.add | apply Moderate.mul
  obtain ⟨b,hb⟩ := hm
  filter_upwards [logarithm.eventually hb,mark_growth b,eventually_ge_atTop 2] with L hl hu hL
  have h₀ : 0 < L := by omega
  have h₁ : 1 ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) hL
  have h₂ : 0 < marks L := lt_of_lt_of_le (pow_pos (by omega) _) hu.1
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),powerError,le_inv_mul_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hl) (by positivity)).trans hu.2

theorem bead (e : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ K ≥ L^3, ∀ i t β, t ∈ Set.Icc (0:ℝ) 1 → |β| ≤ 1 →
      ∀ᶠ n in atTop, MeshLaw.beadEnergy B.T B.E L K n (markRate L) i t β e / (L:ℝ)^3 -
          BeadLaw.expected L G⁻¹ (v*G) i t β e / (L:ℝ)^3 ≤ beadSlack L := by
  obtain ⟨a,ha⟩ := bead_branch B.T B.E B.mesh B.look B.extra B.rows B.options_le B.size B.sheet
    B.base B.unit B.strong B.cold B.repulsion rfl (Sweep.exchange_time v B.positive) B.tail B.mesh.time
  filter_upwards [ha,mark_growth a,bead_rate e a] with L hl hu hr
  intro K hcap i t β ht hβ
  filter_upwards [hl _ hu.1 (marks_side _) K hcap i t β e ht hβ] with n hn
  exact hn.trans (add_le_add hr le_rfl)

end Mott.Profile.Setup
