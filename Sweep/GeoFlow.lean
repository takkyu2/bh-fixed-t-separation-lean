module

public import Sweep.GeoParents

/-! # Transporting a unit mass backwards from each point of a sphere -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

open Sweep.Bits
variable {S : Type} {A : S → Finset S} {f : ℕ → S} {u : S} {i j k n : ℕ}

variable [DecidableEq S] {C : Finset (Finset S)}
variable {x y z : S}

variable [Fintype S]

def sphere (A : S → Finset S) (C : Finset (Finset S)) (x : S) (n : ℕ) :=
  univ.filter (Layer A C x n)

def flow (A : S → Finset S) (C : Finset (Finset S)) (x : S) (i : ℕ) (y z : S) : ℝ :=
  if Layer A C x (i+1) z ∧ Joined A C y z then fraction A C x i z else 0

def tree (A : S → Finset S) (C : Finset (Finset S)) (x : S) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 1
  | n+1, i, y => ∑ z ∈ A y, flow A C x i y z * tree A C x n (i+1) z

theorem tree_nonneg (A : S → Finset S) (C : Finset (Finset S)) (x : S) (n i : ℕ) (y : S) :
    0 ≤ tree A C x n i y := by
  induction n generalizing i y with
  | zero => rw [tree]; exact zero_le_one
  | succ n ih =>
    rw [tree]
    exact sum_nonneg fun _ _ => mul_nonneg
      (ite_nonneg (fraction_nonneg _ _ _ _ _) le_rfl) (ih _ _)

theorem tree_all (A : S → Finset S) (C : Finset (Finset S)) (x : S) (n i : ℕ) (y : S) :
    tree A C x (n+1) i y = ∑ z, flow A C x i y z * tree A C x n (i+1) z := by
  rw [tree]
  refine sum_subset (subset_univ _) fun z _ hz => ?_
  have h : ¬ (Layer A C x (i+1) z ∧ Joined A C y z) := fun h => hz h.2.1
  rw [flow,ite_eq_right h,zero_mul]

theorem flow_norm (A : S → Finset S) (C : Finset (Finset S)) (x : S) (i : ℕ) (z : S) :
    ∑ y ∈ sphere A C x i, flow A C x i y z = if Layer A C x (i+1) z then 1 else 0 := by
  by_cases hz : Layer A C x (i+1) z
  · simp only [flow,hz,true_and,ite_true,← sum_filter]
    have he : (sphere A C x i).filter (fun y => Joined A C y z) = parents A C x i z := by
      ext y; simp [sphere,parents]
    rw [he,sum_const,nsmul_eq_mul,fraction]
    have hh : (0:ℝ) < (parents A C x i z).card := by exact_mod_cast hz.has_parents
    field_simp
  simp [flow,hz]

theorem tree_area (A : S → Finset S) (C : Finset (Finset S)) (x : S) (n i : ℕ) :
    ∑ y ∈ sphere A C x i, tree A C x n i y = ((sphere A C x (i+n)).card : ℝ) := by
  induction n generalizing i with
  | zero => simp [tree]
  | succ n ih =>
    simp only [tree_all]
    rw [sum_comm]
    simp only [← sum_mul,flow_norm,ite_mul,one_mul,zero_mul,← sum_filter]
    rw [show i + (n+1) = i+1+n by omega]
    exact ih _

theorem tree_at_root (A : S → Finset S) (C : Finset (Finset S)) (x : S) (n : ℕ) :
    tree A C x n 0 x = ((sphere A C x n).card : ℝ) := by
  have he : sphere A C x 0 = {x} := by ext; simp [sphere,layer_zero]
  simpa only [he,sum_singleton,zero_add] using tree_area A C x n 0

end Sweep.Geo
