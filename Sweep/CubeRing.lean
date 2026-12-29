module

public import Sweep.CubeAction
public import Sweep.IsleLost

/-! # Disintegration of short permutation currents at a uniform point of each loop -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] {x y k : Site L} {R : ℝ}
open Tags
variable {n : ℕ} {F : Site L → Site L → ℝ} {A : (Site L → ℝ) → ℝ}

open Sweep.Chain
variable {X : Type} [Fintype X] {s : X → Site L} {q : X → ℝ} {Q : ℕ}

open Wind Wind.Resolvent
variable {f : Perm X} {B P : Finset X} {z w : X}

def onLoop (f : Perm X) (u : X → ℝ) (z : X) :=
  (∑ w ∈ loop f z, u w) / (#(loop f z) : ℝ)

theorem loop_subset (hc : Wind.Resolvent.mesh f P = B) (hz : z ∈ B) : loop f z ⊆ B := by
  subst B
  exact fun _ hw => covers hz (mem_loop.mp hw)

theorem onLoop_sum (hc : Wind.Resolvent.mesh f P = B) (u : X → ℝ) :
    ∑ z ∈ B, onLoop f u z = ∑ z ∈ B, u z := by
  have he (z) (hz : z ∈ B) : loop f z = B.filter fun w => f.SameCycle z w := by
    ext w
    rw [mem_filter,← mem_loop]
    exact ⟨fun h => ⟨loop_subset hc hz h,h⟩,And.right⟩
  have hh (z) (hz : z ∈ B) :
      onLoop f u z = ∑ w ∈ B, if f.SameCycle z w then u w / (#(loop f w) : ℝ) else 0 := by
    rw [← sum_filter,← he z hz,onLoop,sum_div]
    exact sum_congr rfl fun w hw => by rw [loop_eq (mem_loop.mp hw)]
  rw [sum_congr rfl hh,sum_comm]
  refine sum_congr rfl fun w hw => ?_
  simp_rw [show ∀ z, f.SameCycle z w ↔ f.SameCycle w z from fun _ => ⟨fun h => h.symm,fun h => h.symm⟩]
  rw [← sum_filter,← he w hw,sum_const,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨w,own f w⟩).ne')

theorem onLoop_small (hu : ∀ z, |q z| ≤ 1) (f : Perm X) (z : X) :
    |onLoop f q z| ≤ 1 := by
  have hp : (0:ℝ) < #(loop f z) := Nat.cast_pos.mpr (card_pos.mpr ⟨z,own f z⟩)
  rw [onLoop,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1
    (fun w _ => hu w)).trans_eq (by simp))

theorem loop_neutral (hc : Wind.Resolvent.mesh f P = B) (hu : primitiveOn f B q n) (hz : z ∈ B) :
    ∑ w ∈ loop f z, q w = 0 := by
  obtain ⟨u,he,_⟩ := hu
  rw [sum_congr rfl (fun w hw => he w (loop_subset hc hz hw)),
    sum_sub_distrib,loop_sum (listed f z),sub_self]

end Mott.Spatial
