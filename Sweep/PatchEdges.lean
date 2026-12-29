module

public import Sweep.PatchMeasure
public import Mott.Mesh

/-! # Cubic adjacency and rates are determined by the same six oriented moves -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Patch
set_option synthInstance.maxSize 512

variable {L P R K n m : ℕ} {x y : Site L} {a b : Site P} {r : ℝ}

theorem cubic_mem {a b : Site L} :
    b ∈ (cubicGraph L).hood a ↔ b = a ∨ (∃ i, ahead a i = b) ∨ ∃ i, ahead b i = a := by
  simp only [cubicGraph,mem_insert,mem_image,mem_filter,mem_univ,true_and]
  apply or_congr_right
  constructor
  · rintro ⟨⟨z,i,_|_⟩,hs,hd⟩
    · change ahead z i = a at hs
      change z = b at hd
      exact Or.inr ⟨i,hd ▸ hs⟩
    change z = a at hs
    change ahead z i = b at hd
    exact Or.inl ⟨i,hs ▸ hd⟩
  rintro (⟨i,hi⟩|⟨i,hi⟩)
  · exact ⟨(a,i,true),rfl,hi⟩
  exact ⟨(b,i,false),hi,rfl⟩

theorem cubic_apply (r : ℝ) (a b : Site L) :
    cubicRates L r a b = ∑ i : Axis,
      ((if ahead b i = a then r else 0) + (if ahead a i = b then r else 0)) := by
  simp only [cubicRates,traffic,Matrix.sum_apply,single_apply,Edge,Fintype.sum_prod_type,
    Fintype.sum_bool,src,dst,ite_true,Bool.false_eq_true,ite_false]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_add_distrib,add_comm]
  congr 1
  · rw [sum_eq_single b]
    · simp [eq_comm]
    · intro x _ h; simp [h]
    simp
  rw [sum_eq_single a]
  · simp [eq_comm]
  · intro x _ h; simp [h]
  simp

theorem same_of_ahead {D : Finset (Site P)} {e : Site P ↪ Site L}
    (hp : 2 ≤ P) (hl : 2 ≤ L)
    (he : ∀ x ∈ D, ∀ i, ahead (e x) i = e (ahead x i)) (r : ℝ) :
    Same e D (cubicGraph P) (cubicGraph L) (cubicRates P r) (cubicRates L r) := by
  refine ⟨?_,traffic_diag hp _,traffic_diag hl _,?_⟩
  · intro x hx y hy
    simp only [cubic_mem,he x hx,he y hy,EmbeddingLike.apply_eq_iff_eq]
  intro x hx y hy
  rw [cubic_apply,cubic_apply]
  exact sum_congr rfl fun i _ => by
    simp only [he x hx,he y hy,EmbeddingLike.apply_eq_iff_eq]

end Mott.Patch

