module

public import Sweep.ShardParts

/-! # Separating the single and mixed energies on the marked arcs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


variable {U T V A : Finset α} {h j k m : ℕ} {i : α}


namespace TestSet
variable (G : TestSet α) {J : ℝ}


def score (f : Perm α) (P : Finset α) (x : α) := G.mass (shard f P x)
def mixed (f : Perm α) (P : Finset α) (x : α) :=
  ∑ y ∈ P.erase x, G.score f P x * G.score f P y
def crossTotal (f : Perm α) (P : Finset α) := ∑ x ∈ P, G.mixed f P x
def diagonal (f : Perm α) (P : Finset α) := ∑ B ∈ fragments f P, G.mass B ^ 2

theorem score_pos (f : Perm α) (P : Finset α) (x : α) : 0 ≤ G.score f P x :=
  G.nonneg _

theorem mixed_pos (f : Perm α) (P : Finset α) (x : α) : 0 ≤ G.mixed f P x :=
  sum_nonneg fun _ _ => mul_nonneg (G.score_pos _ _ _) (G.score_pos _ _ _)

theorem crossTotal_pos (f : Perm α) (P : Finset α) : 0 ≤ G.crossTotal f P :=
  sum_nonneg fun _ _ => G.mixed_pos _ _ _

theorem diagonal_pos (f : Perm α) (P : Finset α) : 0 ≤ G.diagonal f P :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype α] in
theorem joint_eq (V : Finset α) (F : α → α → ℝ) :
    (∑ x ∈ V, ∑ y ∈ V, F x y) =
    ∑ x ∈ V, (F x x + ∑ y ∈ V.erase x, F x y) := by
  refine sum_congr rfl fun x hx => ?_
  exact (sum_erase_add V (F x) hx).symm.trans (add_comm ..)

theorem diagonal_eq (f : Perm α) (P : Finset α) :
    G.diagonal f P = (∑ x ∈ P, G.score f P x ^ 2) + G.darkFourth f P := by
  have hh : Disjoint (P.image (shard f P)) (dark f P) := by
    refine disjoint_left.mpr fun B hb h => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact disjoint_left.mp (mem_filter.mp h).2 (shard_self _ hx) hx
  rw [diagonal,fragments,sum_union hh,sum_image]
  · rfl
  intro x hx y hy he
  exact (mem_shard.mp (he ▸ shard_self f hx : x ∈ shard f P y)).stop hx |>.symm

theorem dark_le (f : Perm α) (P : Finset α) : G.darkFourth f P ≤ G.diagonal f P :=
  sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => sq_nonneg _)

theorem arc_score (f : Perm α) (P : Finset α) :
    G.weigh (arcPower f P) = ∑ x ∈ P, G.score f P x := by
  simp only [show arcPower f P = fun q => ∑ x ∈ P, flow q (shard f P x)^2 from
    funext (shard_sum f P),weigh_sum,score,mass]

theorem arc_bound (f : Perm α) (P : Finset α) :
    G.weigh (arcPower f P) ^ 2 ≤ G.diagonal f P + G.crossTotal f P := by
  rw [arc_score,sq,sum_mul]
  simp only [mul_sum]
  rw [joint_eq,sum_add_distrib,diagonal_eq]
  apply add_le_add_left
  simp only [sq]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem fragment_eval (h : B ∈ fragments f P) (hP : P ⊆ U)
    (hd : ¬Disjoint B U) :
    G.mass B = ∑ x ∈ B ∩ U, (G.score f U x +
      ∑ y ∈ (B ∩ U).erase x, G.pairing (shard f U x) (shard f U y)) := by
  unfold mass
  simp only [fragment_split h hP hd,sq]
  simp only [sum_mul]
  simp only [mul_sum,weigh_sum]
  rw [joint_eq]
  simp only [score,mass,pairing,sq]

end TestSet

end Mott.Wind.Resolvent
