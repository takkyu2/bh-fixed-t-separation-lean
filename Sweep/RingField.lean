module

public import Sweep.CubeRing

/-! # A local difference representation of a union of neutral short loops -/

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

def ringWeight (s : X → Site L) (f : Perm X) (q : X → ℝ) (z : X) (y : Site L) :=
  onLoop f (fun w => q w * probe y (s w)) z

def ringField (s : X → Site L) (f : Perm X) (q : X → ℝ) (B : Finset X) :=
  rootField (Resolvent.place s B) (fun z => ringWeight s f q z)

theorem ring_weight (hc : Wind.Resolvent.mesh f P = B) (hu : primitiveOn f B q n)
    (hz : z ∈ B) (hs : ∀ w ∈ loop f z, separation (s z) (s w) ≤ n) (v : Site L → ℝ) :
    onLoop f (fun w => q w * v (s w)) z =
      ∑ o ∈ ball 0 n, ringWeight s f q z (s z + o) * (v (s z+o)-v (s z)) := by
  simp only [ringWeight,onLoop,div_mul_eq_mul_div,← sum_div,sum_mul]
  conv_rhs => rw [sum_comm]
  congr 1
  calc
    _ = ∑ w ∈ loop f z, q w * (v (s w) - v (s z)) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,loop_neutral hc hu hz,zero_mul,sub_zero]
    _ = _ := by
      refine sum_congr rfl fun w hw => ?_
      rw [← probe_sum (hs w hw),mul_sum]
      exact sum_congr rfl fun o _ => by ring

theorem ring_tests (hc : Wind.Resolvent.mesh f P = B) (hu : primitiveOn f B q n)
    (hs : ∀ z ∈ B, ∀ w ∈ loop f z, separation (s z) (s w) ≤ n) :
    action (Resolvent.place s B) (datum B q) = tests n (ringField s f q B) := by
  funext v
  have he := onLoop_sum hc (fun z => q z * v (s z))
  rw [action,ringField,root_tests]
  refine ((sum_attach B (fun z => q z * v (s z))).trans he.symm).trans ?_
  rw [← sum_attach B (fun z => onLoop f (fun w => q w * v (s w)) z)]
  exact sum_congr rfl fun z _ => ring_weight hc hu z.property (hs z z.property) v

omit [NeZero L] in
theorem ring_size (hs : Crowded s Q) (hq : ∀ x, |q x| ≤ 1)
    (f : Perm X) (B : Finset X) (o x : Site L) :
    |ringField s f q B o x| ≤ Q := by
  have ht (z : B) (y : Site L) : |ringWeight s f q z y| ≤ 1 := by
    refine onLoop_small (fun w => ?_) f z
    unfold probe flag
    split
    · rw [mul_one]; exact hq w
    simp
  exact (root_size (crowded_place hs B) zero_le_one ht o x).trans_eq (mul_one _)

end Mott.Spatial
