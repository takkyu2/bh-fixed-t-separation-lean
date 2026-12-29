module

public import Sweep.BraidDelta

/-! # The ideal pair rate is the product of the two fractions reached -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}



variable {Λ e δ₀ : ℝ}


def reachShare (f : Perm α) (P : Finset α) (n : ℕ) (x : α) :=
  (#(Mott.Marks.start f P n x):ℝ)/n

omit [Fintype α] in
theorem share_unit (f : Perm α) (P : Finset α) (n : ℕ) (x : α) :
    0 ≤ reachShare f P n x ∧ reachShare f P n x ≤ 1 :=
  ⟨by unfold reachShare; positivity,div_le_one_of_le₀ (Nat.cast_le.mpr (start_bound _ _ _ _))
    (Nat.cast_nonneg _)⟩

omit [Fintype α] in
theorem share_full (hx : x ∈ P) (hr : Reach f P x n) (hn : 0 < n) :
    reachShare f P n x = 1 := by
  rw [reachShare,full_start hx hr,div_self (by positivity)]

theorem intensity_delta (hb : D.Built) (hΛ : 0 < Λ) (hn : 0 < n)
    (ht : Λ ≤ touchMass D U c) (h : P ⊆ U) (hx : x ∈ P) (hy : y ∈ P)
    (hne : x ≠ y) (hu : ordinary (D.run c) U k) :
    |intensity D P U n Λ x y c -
      pairContact D (D.run c) P n x y * strength D U n c (touchMass D U c)| ≤
    n * (strengthCap α n Λ * (2*k/Λ)) := by
  rw [intensity,← encounter_sum D hb,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ =>
    high_delta D hb hΛ hn ht h hx hy hne hu z).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (encounter_le D hb _ _ _ _ _) (by unfold strengthCap; positivity)

omit [Fintype ι] in
theorem ideal_intensity (hb : D.Built) (ht : 0 < touchMass D U c)
    (P : Finset α) (hn : 0 < n) (x y : α) :
    (touchDensity D U c * #(Mott.Marks.start (D.run c) P n x) *
      #(Mott.Marks.start (D.run c) P n y)) * strength D U n c (touchMass D U c) =
    reachShare (D.run c) P n x * reachShare (D.run c) P n y := by
  have hm := ht.trans_le (touchMass_le D hb _ _)
  unfold touchDensity strength reachShare
  field_simp

def intensityError (α : Type) [Fintype α] (n k m : ℕ) (Λ R ρ δ : ℝ) :=
  n * (strengthCap α n Λ * (2*k/Λ)) +
    (4 * (δ^2 * (R+m) + ρ*Fintype.card α) + 4*k) * strengthCap α n Λ

end Mott.Wind.Resolvent
