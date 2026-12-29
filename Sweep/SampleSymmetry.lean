module

public import Sweep.SampleCutoff

/-! # All prescribed next-mark permutations have asymptotically equal probability -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open Mott.Profile Mott.Marks
variable {r b C d k : ℕ} {i j : Fin r} {τ : Equiv.Perm (Fin r)} {δ : ℝ}


def orderSymmetric (v g : ℝ) := ∀ r, ∀ τ : Equiv.Perm (Fin r),
  Tendsto (fun L => succession v g τ L - succession v g (1 : Equiv.Perm (Fin r)) L) atTop (𝓝 0)

theorem exchange_symmetric (hv : 1 ≤ v) (hg : 10^19 ≤ g)
    (ht : Tendsto (fun L => tail v g (L^2) L) atTop (𝓝 (θminus v g)))
    (he : Tendsto (P₂ v g) atTop (𝓝 ((θminus v g)^2/2)))
    (h : ∀ δ : ℝ, 0 < δ → ∀ C : ℕ, 0 < C → ∀ k : ℕ,
      ∀ᶠ L : ℕ in atTop, order_estimate L C k b g⁻¹ (Mott.beta (2*v/g) g⁻¹) δ)
    (hij : i ≠ j) (τ : Equiv.Perm (Fin r)) :
    Tendsto (fun L => succession v g (τ * Equiv.swap i j) L - succession v g τ L)
      atTop (𝓝 0) := by
  have h₀ := (moment_limit hv hg ht 2).sub (he.const_mul 2)
  rw [show (θminus v g)^2 - 2*((θminus v g)^2/2) = 0 by ring] at h₀
  obtain ⟨⟨f,hf,hw⟩,_⟩ := ordinary_limits hv hg
  have hu := hw.sub_const (θminus v g)
  rw [sub_self] at hu
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hd,C,hC,δ,hδ,k,hk⟩ := choose_charge b r hε hu
  have hh := h₀.add (volume_charge r d b C δ ((hf k).sub ht))
  rw [zero_add] at hh
  filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop d,h δ hδ C hC k,
    hh.eventually (gt_mem_nhds hk)] with L hL hl ho hx
  rw [Real.dist_eq,sub_zero]
  exact (order_physical (by linarith) (by linarith) hL ho hd hl hij τ).trans_lt hx

theorem all_symmetric (hv : 1 ≤ v) (hg : 10^19 ≤ g)
    (ht : Tendsto (fun L => tail v g (L^2) L) atTop (𝓝 (θminus v g)))
    (he : Tendsto (P₂ v g) atTop (𝓝 ((θminus v g)^2/2)))
    (h : ∀ δ : ℝ, 0 < δ → ∀ C : ℕ, 0 < C → ∀ k : ℕ,
      ∀ᶠ L : ℕ in atTop, order_estimate L C k b g⁻¹ (Mott.beta (2*v/g) g⁻¹) δ) :
    orderSymmetric v g := by
  intro r τ
  induction τ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap τ i j hij ih =>
    simpa only [sub_add_sub_cancel,add_zero] using!
      (exchange_symmetric hv hg ht he h hij τ).add ih

end Sweep
