module

public import Winding.RoadGain

/-! # Parallel fields supported on disjoint groups of physical switches -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind.Road
set_option synthInstance.maxSize 512

open Probe BoxGrid Chime Atlas Passage

variable {α ι : Type} [Fintype α] [Fintype ι]
  {L H g c z n k : ℕ} [NeZero L] {ℓ : Layout H} {i : Axis}
  {x y s t : Site L} {Q : Finset α → Site L → ℕ} {J C K : ℝ}
  {T A : Finset α} {u : ℕ → Site L}
variable {E : Site L → Site L → Finset α → ι → ℝ} {b : Site L → ι → ℝ}
  {W : ι → ℝ} {U : Site L → ℝ}


variable {β : Type} [Fintype β] {R : β → Finset α → ι → ℝ} {M V : ℝ}

theorem parallel_charge (group : ι → β)
    (hd : ∀ a T j, group j ≠ a → R a T j = 0)
    (hp : ∀ a, charge C M V (R a)) :
    charge C (M * Fintype.card β) (V * Fintype.card β) (localSum univ R) := by
  choose f h₁ h₂ h₃ using fun a => (hp a).1
  refine ⟨⟨fun j => f (group j) j,?_,fun j => h₂ (group j) j,?_⟩,?_⟩
  · intro A j
    rw [localSum,sum_eq_single (group j) (fun a _ ha => hd a A j (Ne.symm ha))
      (fun h => (h (mem_univ _)).elim)]
    exact h₁ _ _ _
  · calc
      _ ≤ ∑ j, ∑ a, f a j := sum_le_sum fun j _ =>
        single_le_sum (f := fun a => f a j)
          (fun a _ => (abs_nonneg _).trans (h₁ a ∅ j)) (mem_univ _)
      _ ≤ ∑ _a : β, M := by rw [sum_comm]; exact sum_le_sum fun a _ => h₃ a
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  intro f' A ha
  calc
    _ ≤ ∑ B ∈ (loops f').erase A, ∑ a, oscillation (R a) A B :=
      sum_le_sum fun B _ => osc_sum _ _ _ _
    _ ≤ ∑ _a : β, V := by rw [sum_comm]; exact sum_le_sum fun a _ => (hp a).2 f' A ha
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

variable [DecidableEq ι] (D : Switches ι α) (d ρ : α → ℝ)

theorem pairing_parallel (v : Finset α → ℝ) (f : Perm α) (R : β → Finset α → ι → ℝ) :
    pairing D (Probe.carry (localSum univ R) v) ρ d f =
      ∑ a, pairing D (Probe.carry (R a) v) ρ d f := by
  simp only [pairing,powerIn,Probe.carry,localSum,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  exact sum_comm

omit [Fintype α] [Fintype ι] [Fintype β] [DecidableEq ι] in
theorem field_supported (group : ι → β) (a : β)
    (hs : ∀ s t A j, group j ≠ a → E s t A j = 0)
    (A : Finset α) (j : ι) (hj : group j ≠ a) :
    fieldFor ℓ i Q K E A j = 0 := by
  simp [fieldFor,bundle,localSum,product,hs _ _ _ _ hj]

end Mott.Wind.Road

