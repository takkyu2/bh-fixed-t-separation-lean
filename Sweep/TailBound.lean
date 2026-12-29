module

public import Sweep.Confinement
public import Sweep.HistoryMoment
public import Sweep.Area

/-! # Lifting the cluster estimate to the canonical permutation marginal -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


variable [NeZero K] {z : Film S K n m} {G : Vicinity S} {hp : p ≤ K}
  (D : Chart hp z) {π : Reel p n m}

def sizeAt (G : Vicinity S) (z : Film S K n m) (x : S) :=
  ∑ y ∈ region space (pieces G z) x, (initial z y:ℝ)

def prefactor (k : ℕ) := 4 * Real.exp (1/2 - (k:ℝ)/4)

theorem prefactor_pos (k : ℕ) : 0 < prefactor k :=
  mul_pos (by norm_num) (Real.exp_pos _)

theorem count_tail (rz : Routed G z) (k : ℕ) (x : S) :
    (initial z x:ℝ) * flag ((k:ℝ) < sizeAt G z x) ≤
      prefactor k * marker space cost x (pieces G z) := by
  by_cases h : (k:ℝ) < sizeAt G z x
  · rw [flag_one h,mul_one]
    have he : (initial z x:ℝ) ≤ sizeAt G z x := single_le_sum
      (f := fun y => (initial z y:ℝ)) (fun _ _ => Nat.cast_nonneg _) mem_region
    have ht : sizeAt G z x ≤ 1 + 2 * ∑ u ∈ component space (pieces G z) x, cost u :=
      component_bound rz x
    unfold prefactor marker
    rw [mul_assoc,← Real.exp_add]
    calc
      _ ≤ 4 * Real.exp (sizeAt G z x/4) := by
        linarith only [he,Real.add_one_le_exp (sizeAt G z x/4)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h,ht]))
        (by norm_num)
  rw [flag_zero h,mul_zero]
  exact mul_nonneg (prefactor_pos k).le (Real.exp_pos _).le

def averageMark (p : ℕ) (G : Vicinity S) (z : Film S K n m) :=
  (∑ x, marker space cost x (pieces G z)) / p

theorem mass_bound (rz : Routed G z) (h : D.Follows π) (k : ℕ) :
    Marked.mass k (turn π) ≤ prefactor k * averageMark p G z := by
  rw [Marked.mass,averageMark,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let f := fun x => flag ((k:ℝ) < sizeAt G z x)
  have he : ∑ j, flag (Long k (turn π) j) ≤ ∑ j, f (home D j) := by
    refine sum_le_sum fun i _ => flag_mono fun h' => ?_
    exact (Nat.cast_lt.mpr h').trans_le (orbit_inside D rz h i)
  rw [home_sum] at he
  rw [mul_sum]
  exact he.trans (sum_le_sum fun x _ => count_tail rz k x)

theorem expand_bound (hp : p ≤ K) (rz : Routed G z) (hz : Mott.Closed z)
    (he : ∑ x, initial z x = p) (k : ℕ) :
    (spool hp z).eval (fun π =>
      expandTip (fun q => Marked.mass k q.2) (initial z) (turn π)) ≤
        prefactor k * averageMark p G z := by
  rw [← Weighted.positive_eval]
  refine Weighted.eval_upper _ (by rw [Weighted.positive_total,spool_total]) ?_
  intro π hπ
  rw [expandTip,dite_eq_left he]
  let U := hz.chart hp he
  exact mass_bound U rz (U.follows_of_ne (mem_filter.mp hπ).2) k

theorem central (k p : ℕ) : Central (Marked.mass (p := p) k) := by
  intro τ σ
  unfold Marked.mass
  congr 1
  rw [← Equiv.sum_comp τ]
  simp only [Long,Marked.orbit_conj]

theorem mesh_ratio {B : Matrix S S ℝ} {h t : ℝ} {J : ℕ} (P : MeshLaw p J B h t) (k : ℕ) :
    Marked.traceMass (slice p h B t ^ J) k / symTrace (slice p h B t ^ J) =
      P.law.eval (fun q => Marked.mass k q.2) := by
  have ha := (slice_anonymous p h t B).pow J
  rw [MeshLaw.law,Weighted.unit_eval,tips_total _ ha,Marked.traceMass,
    wire_trace ha (central k p)]
  simp only [Weighted.eval,tips,Fintype.sum_prod_type]

end Mott.Short
