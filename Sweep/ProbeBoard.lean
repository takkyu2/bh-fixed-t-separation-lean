module

public import Sweep.ProbeError

/-! # Uniform error for the physical switching network with all schedules admissible -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero (3*H)] [NeZero p] [DecidableEq τ]
  (ha : B.Aligned π) (g : Garden H L) (off : Site L) (w : Fin (k+1) → Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A₀ : Fin (k+1) → Point → Prop}


open Stack Wind.Resolvent Sweep.Chain
variable {D : Calendar τ l₀ d} {c : Toss B.Mark} {l F m₀ : ℕ}


open Cylinder
variable [Fintype τ] {η : ℝ}
variable (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε)

def lit :=
  ∀ off, canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad
    (shiftedTest ℓ h g off B.cal B.two B.large (hu.plan.run α)
      (hu.plan.run ((reflectTime N M).trans α)) θ B.bag))

def crowdedFilm (J : ℕ) :=
  Crowded (Wind.Resolvent.place B.chart.site (activeFilm B)) J

omit [NeZero (3*H)] [NeZero K] [NeZero L] [NeZero p] [DecidableEq τ] [Fintype τ] in
theorem comparison_large (ℓ : Layout H) (k N M l J : ℕ) :
    J+3 ≤ comparisonCost ℓ k N M l J := by
  have h : J+3 ≤ routeCost J (outerAt ℓ k N M l) :=
    Nat.le_mul_of_pos_left _ (pow_pos (by unfold Mott.Patch.width; omega) _)
  unfold comparisonCost
  exact h.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide)))

include ha in
theorem board_error (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M) (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (ht : k+1 ≤ ℓ.b^ℓ.n) (hd : Stack.roomy ℓ (k+1) M (week (k+1) N M * F))
    (hs : RouteSizes ℓ k N M l J m₀ L η) (he : 0 < η) (hv : η ≤ 1/2)
    (hy : B.lit h α g hu) (hJ : B.crowdedFilm J) :
    boardLoss B he hv (comparisonCost ℓ k N M l J) m₀ π ≤
      errorCost η #(activeFilm B) * ((L:ℝ)^3 * roofLoss ℓ ε +
        #(activeFilm B) * Real.exp (-η*F)) := by
  let E (c : Toss B.Mark) := ∀ off,
    B.established h α ha g off ℓ (week (k+1) N M * F) c
  have hE : (fair B.Mark).law.event (fun c => ¬E c) ≤ (L:ℝ)^3 * roofLoss ℓ ε := by
    refine ((fair B.Mark).law.event_union univ (fun off c =>
      ¬B.established h α ha g off ℓ (week (k+1) N M * F) c) ?_).trans ?_
    · intro c _ hn
      obtain ⟨off,hf⟩ := not_forall.mp hn
      exact ⟨off,mem_univ _,hf⟩
    simpa only [sum_const,card_univ,site_card,Nat.cast_pow,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun off _ =>
        B.establish h α ha g off hcal ho hu hz hc hb hh ht hd (hy off)
  have hQ : Crowded (Wind.Resolvent.place B.chart.site (activeFilm B)) (comparisonCost ℓ k N M l J) :=
    fun z => (hJ z).trans ((Nat.le_add_right J 3).trans (comparison_large ℓ k N M l J))
  rw [boardLoss,failureLoss,ite_eq_left hQ]
  have h₁ := probe_error (smallCircuit B π) he hv E hE
    (fun _ hh P hf => B.established_normal h α ha g hcal ho hz hs he hh hJ hf)
  rw [Fintype.card_coe] at h₁
  refine mul_le_mul ?_ h₁ (Weighted.event_nonneg _ _) (error_nonneg he _)
  unfold worst errorCost
  rw [card_univ,Fintype.card_coe]
  exact le_mul_of_one_le_right (by positivity) (by simpa using
    (show 0 ≤ (#(activeFilm B):ℝ) * η by positivity))

end Book
end Mott
