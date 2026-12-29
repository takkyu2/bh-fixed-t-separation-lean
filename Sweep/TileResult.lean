module

public import Sweep.TileTrial

/-! # Construction at fixed coupling and inverse temperature for all large integer sides -/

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


open Scene

abbrev calendar := B.E.book B.T.blocks.calendar
abbrev Trials (a L K : ℕ) := Trial B.calendar (2*v/G) G⁻¹ B.w a L K

theorem trials :
    ∃ a : ℕ, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (K : ℕ) [NeZero K], L^3 ≤ K →
      ∃ P : B.Trials a L K, ∀ᶠ n in atTop, P.paid n := by
  obtain ⟨a,ha⟩ := tile_branch B.T B.E B.mesh B.look B.extra B.rows B.options_le B.size
    B.sheet B.base B.unit B.strong B.cold
  refine ⟨a,?_⟩
  filter_upwards [ha,mark_growth a,mark_growth (a*1000),eventually_ge_atTop 3,
      Mott.large_eventually B.m (((B.m+1:ℕ):ℝ)*B.w)] with L hl hu ht hL hv
  intro inst K instK hK
  have h₁ : 1 ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) (by omega)
  have hh : ((Nat.log 2 L)^a)^1000 ≤ marks L := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right h₁ (Nat.le_add_right _ 2)).trans ht.1
  obtain ⟨A,hi,he,hf⟩ := hl _ hu.1 (marks_side _) _ le_rfl hh hL
  let P : B.Trials a L K := ⟨B.mesh,hK,hL,hv,A,hi,he.le⟩
  exact ⟨P,hf K P.two hK⟩

end Mott.Profile.Setup
