module

public import Sweep.WideEvent
public import Sweep.Bridge
public import Winding.MacroTransfer

/-! # Reading a winding event on the physical timed law and on the canonical word law -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel

variable {i : Axis} {h : History L n} {A : Finset (Label L)} {d ρ q : ℝ}

open Mott.Wind.Spec

theorem event_sum (hv : 0 ≤ v) (hg : 0 < g) (ρ q : ℝ) (i : Axis) (L : ℕ) :
    HasSum (fun z : Mott.Wind.Sample L => if crosses ρ q i z.2 then
      Mott.Wind.density (1/g) (v*g) z else 0) (chance v g ρ q i L) := by
  let F (z : Mott.Wind.Sample L) := mass v g z.2 * wideHit ρ q i z.2
  have hf (z) : 0 ≤ F z := mul_nonneg (mass_nonneg hv hg.le z.2)
    (by unfold wideHit; split <;> positivity)
  have hsum : HasSum F (chance v g ρ q i L) := by
    have ht := chance_sum hv hg.le ρ q i L
    unfold block at ht
    have hs : Summable F := (summable_sigma_of_nonneg hf).2
      ⟨fun _ => (hasSum_fintype _).summable,
        by simpa only [tsum_fintype,F] using ht.summable⟩
    exact ht.sigma_of_hasSum (fun _ => hasSum_fintype _) hs
  refine hsum.congr_fun fun z => ?_
  simp only [F,wideHit,mul_ite,mul_one,mul_zero,Mott.Wind.density,one_div,mass_eq v hg]

theorem chance_eq (hl : 0 < L) (hv : 0 < v) (hg : 0 < g) (ρ : ℝ) {b : ℝ} (hb : 0 ≤ b) (i : Axis) :
    (timedGibbs L g 1 v).real (macroEvent L ρ b i) =
      chance v g ρ (b^2*L) i L := by
  let P (p : Mott.Wind.Spec.Path L) := ∃ A ∈ cycles p.1,
    ρ * (L:ℝ)^3 ≤ A.card ∧ b * Real.sqrt L ≤ |pathTurns i p A|
  refine Mott.Wind.Time.timed_event hl hg zero_le_one hv P
    (fun z => crosses ρ (b^2*L) i z.2) ?_ (event_sum hv.le hg _ _ i L)
  intro z hz
  unfold P crosses
  refine exists_congr fun A => and_congr_right fun hA => ?_
  rw [Mott.Wind.Time.record_turn,Mott.Wind.quotient_turns hl i z hz A hA]
  have hh := sq_le_sq₀ (mul_nonneg hb (Real.sqrt_nonneg (L:ℝ)))
    (abs_nonneg (Mott.Wind.turn z.2.2.2 i A:ℝ))
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg L),sq_abs] at hh
  rw [← hh,selected,Nat.cast_pow]
  rfl

end Kernel
end Sweep

