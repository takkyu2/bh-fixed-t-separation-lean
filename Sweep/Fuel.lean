module

public import Sweep.LoopLoad
public import Sweep.HistoryMoment

/-! # Marking the number of hops in each spatial component -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


variable [NeZero K] {z : Film (Site L) K n m} {hp : p ≤ K}
  (D : Chart hp z) {π : Reel p n m}

theorem population_nonneg (u : Film S K n m) : 0 ≤ cost u := by
  have h : ∑ x ∈ space u, ((initial u x:ℝ) - 1) = (excess u:ℝ) := by
    have he : (excess u:ℝ) = ∑ x, ((initial u x:ℝ) - 1) := by
      simp [excess,sum_sub_distrib]
    rw [he]
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    rw [outside (fun h => hx (mem_space.mpr ⟨0,h⟩)),Nat.cast_one,sub_self]
  rw [cost,← h,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,add_sub_cancel]
  positivity

def trafficCost (u : Film S K n m) : ℝ := cost u + ((moving u).card:ℝ)/10

def boosted (r : ℝ) := Real.exp (1/10)*r

theorem boost_identity (hl : 3 ≤ L) (r w h : ℝ) (u : Film (Site L) K n m) :
    localRate r w h u * Real.exp (trafficCost u) =
      localRate (boosted r) w h u * Real.exp (cost u) := by
  unfold trafficCost boosted localRate
  rw [film_scale (by omega : 2 ≤ L),← Real.exp_nat_mul,
    show (moving u).card * ((1:ℝ)/10) = ((moving u).card:ℝ)/10 by ring,Real.exp_add]
  ring

def fuel (z : Film (Site L) K n m) (x : Site L) :=
  marker space trafficCost x (pieces (cubicGraph L) z)

theorem fuel_pos (z : Film (Site L) K n m) (x : Site L) : 0 < fuel z x :=
  Real.exp_pos _

theorem fuel_high (z : Film (Site L) K n m) (x : Site L)
    (hh : (L:ℝ) ≤ workload (cubicGraph L) z x) :
    workload (cubicGraph L) z x ^ 2 ≤ 800 * Real.exp (-(L:ℝ)/20) * fuel z x := by
  let H := workload (cubicGraph L) z x
  have hp : 0 ≤ H := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have he : H^2 ≤ 800 * Real.exp (H/20) := by
    have h := Real.pow_div_factorial_le_exp (H/20) (by positivity) 2
    norm_num [Nat.factorial] at h
    linarith only [h]
  have ht : 0 ≤ ∑ u ∈ component space (pieces (cubicGraph L) z) x, cost u :=
    sum_nonneg fun _ _ => population_nonneg _
  rw [fuel,marker,mul_assoc,← Real.exp_add]
  refine he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  simp only [trafficCost,sum_add_distrib,← sum_div]
  unfold H workload
  unfold workload at hh
  linarith only [hh,ht]

open Wind

theorem step_wire_bound (hl : 3 ≤ L) (rz : Routed (cubicGraph L) z)
    (h : D.Follows π) (i : Axis) {A : Finset (Port p n m)} (ha : A ∈ loops (dial π)) :
    Wind.cost (filmD hp (seam i) z) A ≤ 800 * Real.exp (-(L:ℝ)/20) * ∑ x, fuel z x := by
  obtain ⟨a,rfl⟩ := has_root ha
  have he := winding_load D hl rz h i a
  dsimp only at he
  rw [Wind.cost]
  have hf := single_le_sum (s := univ) (f := fuel z) (fun x _ => (fuel_pos z x).le)
    (mem_univ (D.site a))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by positivity))
  rcases he with he | ⟨hu,hb⟩
  · rw [he,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (fuel_pos _ _).le
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans (fuel_high _ _ hu)

include D in
theorem wire_bound (hl : 3 ≤ L) (rz : Routed (cubicGraph L) z)
    (h : D.Follows π) (i : Axis) :
    self (filmD hp (seam i) z) (dial π) ≤
      (p * (800 * Real.exp (-(L:ℝ)/20))) * ∑ x, fuel z x := by
  have hn : 0 ≤ ∑ x, fuel z x := sum_nonneg fun x _ => (fuel_pos _ _).le
  unfold self
  refine (sum_le_sum fun A hA => step_wire_bound D hl rz h i hA).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc (p:ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (loops_card π)) (by positivity)

end Mott.Short
