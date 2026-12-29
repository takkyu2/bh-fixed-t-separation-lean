module

public import Sweep.JumpCover
public import Winding.MeshLimit

/-! # A winding circuit needs at least L hops in its own component -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


open Wind
variable {z : Film (Site L) K n m} {hp : p ≤ K}
  (D : Chart hp z) {π : Reel p n m} {A : Finset (Port p n m)}

def cut (i : Axis) (x y : Site L) : ℤ :=
  if (y i).val + 1 < (x i).val then 1 else if (x i).val + 1 < (y i).val then -1 else 0

theorem cut_eq (i : Axis) (x y : Site L) : (cut i x y : ℝ) = seam i x y := by
  simp [cut,seam]

theorem step_seam (hl : 3 ≤ L) (i : Axis) (x y : Site L)
    (ht : y ∈ (cubicGraph L).hood x) :
    |((y i).val:ℝ) - (x i).val + L * seam i x y| ≤
      (if y ≠ x then (1:ℝ) else 0) := by
  by_cases hy : y = x
  · subst y; simp
  rw [ite_eq_left hy]
  obtain ⟨e,he,rfl⟩ := mem_image.mp ((mem_insert.mp ht).resolve_left hy)
  obtain ⟨_,rfl⟩ := mem_filter.mp he
  have hh : ((dst e i).val:ℝ) - (src e i).val + L * (across e i:ℝ) = step e i := by
    exact_mod_cast edge_lift e i
  rw [seam_edge hl i e,hh]
  unfold step
  split_ifs <;> norm_num

theorem physical (i : Axis) (a : Port p n m) :
    filmD hp (seam i) z a = seam i (D.site a) (D.dest a) := by
  rw [filmD,← D.showDraw a.1,legValue_seat]
  rfl

include D in
theorem integral (i : Axis) (A : Finset (Port p n m)) :
    ∃ b : ℤ, (∑ a ∈ A, filmD hp (seam i) z a) = (b:ℝ) := by
  refine ⟨∑ a ∈ A, cut i (D.site a) (D.dest a),?_⟩
  simp only [Int.cast_sum,cut_eq,physical D]

theorem lift_loop (hl : 3 ≤ L) (rz : Routed (cubicGraph L) z)
    (h : D.Follows π) (i : Axis) (ha : A ∈ loops (dial π)) :
    (L:ℝ) * |∑ a ∈ A, filmD hp (seam i) z a| ≤ (steps D A).card := by
  let f := fun a => ((D.site a i).val:ℝ)
  let d := filmD hp (seam i) z
  have he : ∑ a ∈ A, (f (dial π a) - f a + (L:ℝ)*d a) =
      (L:ℝ) * ∑ a ∈ A, d a := by
    rw [sum_add_distrib,sum_sub_distrib,loop_sum ha f,sub_self,zero_add,mul_sum]
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L), ← abs_mul, ← he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have eq : ((steps D A).card:ℝ) =
      ∑ a ∈ A, if D.dest a ≠ D.site a then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [eq]
  refine sum_le_sum fun a _ => ?_
  obtain ⟨k,hk⟩ := located D a
  have ht : D.dest a ∈ (cubicGraph L).hood (D.site a) := by
    rw [hk]; exact rz _ _ _ k
  dsimp only [d,f]
  rw [physical D,h]
  exact step_seam hl i _ _ ht

variable [NeZero K]

def workload (G : Vicinity S) (z : Film S K n m) (x : S) : ℝ :=
  ∑ u ∈ component space (pieces G z) x, ((moving u).card:ℝ)

theorem winding_load (hl : 3 ≤ L) (rz : Routed (cubicGraph L) z)
    (h : D.Follows π) (i : Axis) (a : Port p n m) :
    let B := loop (dial π) a
    let d := ∑ u ∈ B, filmD hp (seam i) z u
    let H := workload (cubicGraph L) z (D.site a)
    d = 0 ∨ ((L:ℝ) ≤ H ∧ |d| ≤ H) := by
  intro B d H
  have ht : (L:ℝ) * |d| ≤ H := by
    refine (lift_loop D hl rz h i (listed _ a)).trans ?_
    unfold H workload
    exact_mod_cast step_count D rz h a
  by_cases he : d = 0
  · exact Or.inl he
  have hn : 1 ≤ |d| := by
    obtain ⟨b,hb⟩ := integral D i B
    change d = (b:ℝ) at hb
    have h' : b ≠ 0 := fun he' => he (by rw [hb,he',Int.cast_zero])
    rw [hb]
    exact_mod_cast (by rw [abs_eq_max_neg]; omega : (1:ℤ) ≤ |b|)
  exact Or.inr ⟨(le_mul_of_one_le_right (Nat.cast_nonneg _) hn).trans ht,
    (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (by omega : 1 ≤ L))).trans ht⟩

end Mott.Short
