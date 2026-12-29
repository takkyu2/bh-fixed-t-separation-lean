module

public import Sweep.TileDraw

/-! # Film tests for sufficiently dense and well connected switch boards -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Sweep.Chain Wind.Scale Spatial
variable {τ : Type} [Fintype τ] [DecidableEq τ] {L K n m p d : ℕ} [NeZero K] [NeZero p]
  (B : Book τ L K n m p d) {Q l F : ℕ} {ρ : ℝ}



def preparedFor (Q l : ℕ) (ρ : ℝ) :=
  Crowded B.floorSite Q ∧ ∃ η : ℝ, ∃ F : ℕ, 0 < η ∧ η ≤ ρ ∧
    ∀ π, B.Aligned π →
      Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * tileRisk (smallCircuit B π) η B.floorSite Q l F) 0

def breakdown (Q l : ℕ) (ρ : ℝ) :=
  if B.preparedFor Q l ρ then (0:ℝ) else (#(activeFilm B):ℝ)^4

omit [DecidableEq τ] in
theorem floor_min : p ≤ #(activeFilm B) := by
  have hh : row p n m ⊆ activeFilm B := fun _ h => mem_union_left _ (mem_union_left _ h)
  simpa only [row_card] using card_le_card hh

theorem breakdown_le (Q l : ℕ) (ρ : ℝ) : B.breakdown Q l ρ ≤ (#(activeFilm B):ℝ)^4 := by
  unfold breakdown
  split
  · positivity
  exact le_rfl

theorem breakdown_flag (Q l : ℕ) (ρ : ℝ) :
    flag (¬B.preparedFor Q l ρ) * (p:ℝ)^4 ≤ B.breakdown Q l ρ := by
  unfold breakdown
  split
  · rename_i h
    simp [h,flag]
  rename_i h
  rw [flag_one h,one_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr B.floor_min) _

end Mott.Book
