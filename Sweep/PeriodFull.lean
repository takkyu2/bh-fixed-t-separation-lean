module

public import Sweep.PeriodPackage

/-! # All integer return and wavelength tests at a common resolution -/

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
variable {K L a b : ℕ} [NeZero K] [NeZero L]

theorem power (P : B.Trials a L K)
    (h : ∀ t : ℕ, (Nat.log 2 L)^b ≤ t → t^1000 ≤ marks L →
      ∀ R : ℝ, (t:ℝ)^100000 ≤ R → R ≤ L → ∀ᶠ n in atTop,
        MeshLaw.lowMesh B.T B.E L K n (markRate L) R / (L:ℝ)^3 * t ≤
          (Nat.log 2 L:ℝ)^b) :
    ∀ᶠ n in atTop, P.spectrum b n := by
  let X := Fin (marks L + 1) × Fin (L+1)
  let F (n : ℕ) (x : X) := (Nat.log 2 L)^b ≤ x.1.val → x.1.val^1000 ≤ marks L →
    x.1.val^100000 ≤ x.2.val →
      (P.law n).eval (low x.2.val) / (L:ℝ)^3 * x.1.val ≤ (Nat.log 2 L:ℝ)^b
  have he : ∀ᶠ n in atTop, ∀ x, F n x := by
    refine eventually_all.mpr ?_
    rintro ⟨t,R⟩
    by_cases hc : (Nat.log 2 L)^b ≤ t.val ∧ t.val^1000 ≤ marks L ∧ t.val^100000 ≤ R.val
    · filter_upwards [h t.val hc.1 hc.2.1 R.val (by exact_mod_cast hc.2.2)
        (by exact_mod_cast Nat.le_of_lt_succ R.isLt)] with n hn
      intro _ _ _
      have h₀ := low_eq (n := n) P.hw P.hi.fits.small P.hi.fits.upper P.two P.side P.capacity
        B.T B.E R.val
      rw [← P.rate] at hn
      exact le_trans (le_of_eq (congrArg (fun v => v / (L:ℝ)^3 * t.val) h₀)) hn
    exact Eventually.of_forall fun _ h₁ h₂ h₃ => (hc ⟨h₁,h₂,h₃⟩).elim
  filter_upwards [he] with n hn
  intro t ht hu R hr hl
  exact hn (⟨t,Nat.lt_succ_of_le ((Nat.le_self_pow (by decide : 1000 ≠ 0) _).trans hu)⟩,
    ⟨R,Nat.lt_succ_of_le hl⟩) ht hu hr

end Mott.Profile.Setup
