module

public import Sweep.DuoStep

/-! # Finite score exhaustion for the all-integer comparison of winding per side -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial.Duo
set_option synthInstance.maxSize 512


open Patch Spatial Spatial.Bands Viewer
open scoped Fin.NatCast
set_option exponentiation.threshold 250000000000
variable {τ : Type} {d m a p C J L M K n l k h q j t R D o e : ℕ}
  {ε δ η c T ξ σ w s r v g : ℝ} {cal : Calendar τ m d} {i : Axis}

variable [Fintype τ] [DecidableEq τ]


theorem uniform (cal : Calendar τ m d) (s r w : ℝ) (a p C J : ℕ) (v g : ℝ)
    (i : Axis) (hξ : 0 < ξ) :
    ∀ᶠ z in large cal s r w a, close p C J v g i ξ z := by
  obtain ⟨l,h,c,ε,δ,hh,hc,hε,hd,h₁,hb⟩ := outer_scale J hξ
  obtain ⟨σ,hσ,hs⟩ := fraction δ h₁
  refine Weighted.finite_steps (grade i J (σ^2)) (close p C J v g i ξ)
    (by positivity : 0 < (σ^2)^2)
    (b:=6*(slopeCap (stressLimit J) (σ^2))^2) ?_
    (step cal s r w a p C v g i hξ hh hc hε hd hσ hs hb)
  exact fun o => Eventually.of_forall fun z => combined_range z.P z.Q z.n i J (by positivity) o

theorem threshold (cal : Calendar τ m d) (s r w : ℝ) (a p C J : ℕ) (v g : ℝ)
    (i : Axis) (hξ : 0 < ξ) :
    ∃ N : ℕ, ∀ (L M K n : ℕ) [NeZero L] [NeZero M] [NeZero K],
      N ≤ L → N ≤ M → ∀ (P : Trial cal s r w a L K) (Q : Trial cal s r w a M K),
      P.audited p C J v g n i → Q.audited p C J v g n i →
      |Sweep.I v g i L/L - Sweep.I v g i M/M| < ξ := by
  have he := uniform cal s r w a p C J v g i hξ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_comap.mp he)
  refine ⟨N,?_⟩
  intro L M K n _ _ _ hl hm P Q
  exact hN (min L M) (le_min hl hm) ⟨L,M,K,n,P,Q⟩ rfl

end Mott.Scene.Trial.Duo
