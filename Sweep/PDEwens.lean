module

public import Sweep.PDMomentCount

/-! # The exchangeable stick partition gives the finite permutation count -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace PD3
set_option synthInstance.maxSize 512

open MeasureTheory

/- Adapted from interchange-pd3-lean (PD3/MatchedMoments.lean, Apache-2.0).
   Only the random stick calculation is used. -/

variable {I : Type} [Fintype I] {d : I → ℕ}

abbrev Draw (d : I → ℕ) := Σ i, Fin (d i)

def mixed (d : I → ℕ) (w : ℕ → ℝ) := ∏ i, ∑' j, w j ^ d i

namespace Ewens

theorem scaled_power (θ : ℝ) (u : Sticks) (k : ℕ) (l : 0 < k) :
    (∑' j, (θ * pd u j)^k) = θ^k * powerMass k u := by
  simp_rw [mul_pow,tsum_mul_left,(pd_power u l).tsum_eq]

variable [DecidableEq I]

theorem ranked_moment (θ : ℝ) (v : ∀ i, 0 < d i) :
    (∫ u, mixed d (fun j => θ * pd u j) ∂sticks) =
      θ ^ Fintype.card (Draw d) *
        (((choices (proj d) univ).card:ℝ) / (Nat.factorial (Fintype.card (Draw d)):ℝ)) := by
  unfold mixed
  simp_rw [fun u i => scaled_power θ u (d i) (v i),prod_mul_distrib,
    prod_pow_eq_pow_sum,integral_const_mul,product_integral v]
  rw [← order_univ]
  rfl

theorem blocks (τ : Equiv.Perm (Draw d)) :
    τ ∈ choices (proj d) univ ↔ ∀ i a b, τ.SameCycle ⟨i,a⟩ ⟨i,b⟩ := by
  simp only [choices_mem,Fits,Inside,pile_mem,mem_univ,true_implies,not_true_eq_false,
    false_implies,implies_true,true_and,proj,connected]
  constructor
  · exact fun h i a b => h ⟨i,a⟩ ⟨i,b⟩ rfl
  rintro h ⟨i,a⟩ ⟨j,b⟩ (rfl : i = j)
  exact h _ _ _

end Ewens

end PD3
