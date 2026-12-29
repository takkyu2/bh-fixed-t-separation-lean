module

public import Sweep.ReserveBlock

/-! # One-sided averaging cubes and the region of sites on which they depend -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Catalogue Tags
variable {L R a d : ℕ} [NeZero L] {x y : Site L}

def offset (L : ℕ) [NeZero L] (u : Site a) : Site L := fun j => ⟨(u j).val % L, Nat.mod_lt _ (NeZero.pos L)⟩

def cube (x : Site L) (a : ℕ) := univ.image fun u : Site a => x + offset L u

theorem mem_cube {a : ℕ} : y ∈ cube x a ↔ ∃ u : Site a, x + offset L u = y := by
  simp [cube]

theorem offset_val (ha : a ≤ L) (u : Site a) (j : Axis) :
    (offset L u j).val = (u j).val := by
  simp [offset,Nat.mod_eq_of_lt ((u j).isLt.trans_le ha)]

theorem offset_inj (ha : a ≤ L) (x : Site L) :
    Function.Injective (fun u : Site a => x + offset L u) := by
  intro u v h
  have he : offset L u = offset L v := add_left_cancel h
  exact funext fun i => Fin.ext (by rw [← offset_val ha u,← offset_val ha v,he])

theorem cube_card (ha : a ≤ L) (x : Site L) : #(cube x a) = a^3 := by
  rw [cube,card_image_of_injective _ (offset_inj ha x),card_univ,site_card]

theorem offset_length (ha : a ≤ L) (x : Site L) (u : Site a) :
    separation x (x + offset L u) ≤ 3*a := by
  have he (j : Axis) : ringSep (x j) (x j + offset L u j) ≤ a := by
    rw [add_comm]
    simpa only [zero_add] using (Circle.dist_shift (0:Fin L) (offset L u j) (x j)).le.trans
      (le_trans (min_le_left _ _ : ringSep 0 (offset L u j) ≤ _) (by
        rw [offset_val ha]; simp [Nat.dist,(u j).isLt.le]))
  exact (sum_le_sum fun j _ => he j).trans (by simp [Axis])

theorem cube_sheet (h : 2 * width (3*a+d) ≤ L) (x : Site L) :
    (2 * #(ball x (3*a+d)) ≤ Fintype.card (Site L)) ∧
    ∀ y ∈ cube x a, ball y d ⊆ ball x (3*a+d) := by
  have hw : width (3*a+d) ≤ L := by omega
  have ha : a ≤ L := by unfold width at hw; omega
  constructor
  · have hc : #(ball x (3*a+d)) ≤ width (3*a+d)^3 := by
      simpa only [sheet,card_product,card_univ,Fintype.card_fin,zero_add,one_mul]
        using ball_count hw x 0
    rw [site_card]
    refine (Nat.mul_le_mul_left 2 hc).trans (le_trans ?_ (Nat.pow_le_pow_left h 3))
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  intro y hy z hz
  obtain ⟨u,rfl⟩ := mem_cube.mp hy
  exact mem_ball.mpr ((sep_triangle _ _ _).trans
    (Nat.add_le_add (offset_length ha x u) (mem_ball.mp hz)))

end Mott.Spatial
