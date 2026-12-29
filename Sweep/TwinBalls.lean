module

public import Sweep.ApartMean
public import Mott.Clearance

/-! # Local observations in two separated spatial balls -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε : ℝ}
  {x y : Site L}


theorem separated (hh : 2*R+1 < separation x y) (m : ℕ) :
    Disjoint (((cubicGraph L).cylinder m).near (sheet m (ball x R))) (sheet m (ball y R)) := by
  apply disjoint_left.mpr
  intro c hc hy
  obtain ⟨a,ha,he⟩ := Vicinity.mem_near _ |>.mp hc
  have ha' := mem_ball.mp (mem_product.mp ha).2
  have hy' := mem_ball.mp (mem_product.mp hy).2
  have ht := sep_triangle x c.2 y
  rw [sep_symm c.2 y] at ht
  have := cylinder_step x a c he
  omega

theorem narrow_sheet (x : Site L) (m : ℕ) (hd : d ≤ R) :
    sheet m (ball x d) ⊆ sheet m (ball x R) :=
  fun _ ha => mem_product.mpr ⟨mem_univ _,mem_ball.mpr ((mem_ball.mp
    (mem_product.mp ha).2).trans hd)⟩

def eitherRadius (x y : Site L) (c : Cell (Site L) m) := min (radius x c) (radius y c)

theorem either_radial [NeZero K] (x y : Site L) :
    (catalog (cubicGraph L) K n m).Profile (eitherRadius x y) := by
  intro p hp a ha b hb
  rw [eitherRadius,eitherRadius,← min_add_add_right]
  exact min_le_min (radial x p hp a ha b hb) (radial y p hp a ha b hb)

theorem sample_product [NeZero K] (hr : 0 ≤ r) (ht : 0 ≤ t) (x y : Site L) (d k : ℕ) :
    (catalog (cubicGraph L) K n m).Local (sheet m (ball x d) ∪ sheet m (ball y d))
      (fun Z => sample x d k r t Z * sample y d k r t Z) := by
  have hx := sample_local (K := K) (n := n) (m := m) hr ht x d k
  have hy := sample_local (K := K) (n := n) (m := m) hr ht y d k
  constructor
  · intro Z
    exact ⟨mul_nonneg (hx.1 Z).1 (hy.1 Z).1,
      (mul_le_mul (hx.1 Z).2 (hy.1 Z).2 (hy.1 Z).1 zero_le_one).trans_eq (one_mul _)⟩
  intro A B h
  refine congrArg₂ (· * ·) (hx.2 A B ?_) (hy.2 A B ?_)
  · exact fun p ⟨v,hv,he⟩ => h p ⟨v,mem_union_left _ hv,he⟩
  exact fun p ⟨v,hv,he⟩ => h p ⟨v,mem_union_right _ hv,he⟩

end Mott.Tags

