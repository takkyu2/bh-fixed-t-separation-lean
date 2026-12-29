module

public import Sweep.MintRate

/-! # Uniform integrability for the energy per volume on growing integer tori -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 2500000

open Patch Spatial.Bands Weighted
variable {p C j l b : ℕ} [NeZero b] {i : Axis} {u v : Site L}
  {v₀ g z δ : ℝ} (W : Scene τ L K n m d → ℝ) (U : P.Potential n)
  (hW : ∀ x, W x ∈ Set.Icc (0:ℝ) 1)


theorem energy_integrable (cal : Calendar τ m d) (s r w : ℝ) (a p C j : ℕ) (v₀ g : ℝ)
    (i : Axis) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ K n : ℕ, ∀ [NeZero K],
      ∀ P : Trial cal s r w a L K, P.audited p C j v₀ g n i →
        ∀ W : Scene τ L K n m d → ℝ, (∀ x, W x ∈ Set.Icc (0:ℝ) 1) →
          (P.law n).eval W ≤ ε L → P.whole W i ≤ δ := by
  have h₀ : 0 < δ / 6 := by positivity
  obtain ⟨l,hl⟩ := ((broadRate_zero j).eventually (ge_mem_nhds h₀)).exists
  obtain ⟨z,hz,hz'⟩ := losses_small (stressLimit j) (2^l) h₀
  filter_upwards [(fineRate_zero j).eventually (ge_mem_nhds h₀),hε.eventually hz',
    eventually_ge_atTop (2^l)] with L hL he hb
  intro _ K n _ P ha W hW hw
  refine (P.allot_small W hW ha hb hz hw).trans ?_
  linarith only [Set.mem_Iic.mp hl,Set.mem_Iic.mp hL,he]

end Mott.Scene.Trial
