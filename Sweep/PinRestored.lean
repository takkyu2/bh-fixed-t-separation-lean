module

public import Sweep.PinTrace

/-! # Restoring one unmarked cycle and summing over retained sets -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


def dark (f : Perm α) (P : Finset α) : Finset (Finset α) :=
  (loops f).filter (fun C => Disjoint C P)

theorem restore (h : C ∈ dark f P) : One f (mesh f P ∪ C) P :=
  one_iff.mpr ⟨C,(mem_filter.mp h).1,(mem_filter.mp h).2,rfl⟩

theorem restored_set (h : C ∈ dark f P) : (mesh f P ∪ C) \ mesh f P = C := by
  have ht := restore h
  obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  exact gap (add_one f P x) ht.1

theorem sum_restore (f : Perm α) (P : Finset α) (F : Finset α → Finset α → ℝ) :
    (∑ B : Finset α, if One f B P then F B (B \ mesh f P) else 0) =
      ∑ C ∈ dark f P, F (mesh f P ∪ C) C := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun C _ => mesh f P ∪ C) ?_ ?_ ?_ ?_
  · exact fun C h => mem_filter.mpr ⟨mem_univ _,restore h⟩
  · intro C hc C' hc' he
    rw [← restored_set hc,he,restored_set hc']
  · intro B h
    obtain ⟨C,hC,hd,he⟩ := one_iff.mp (mem_filter.mp h).2
    exact ⟨C,mem_filter.mpr ⟨hC,hd⟩,he⟩
  intro C h; rw [restored_set h]

theorem sum_lost (f : Perm α) (P : Finset α) (w : Finset α → ℝ)
    (q : Finset α → α → ℝ) (k : ℕ) (hk : k ≠ 0) :
    (∑ B : Finset α, w B * lost f B P (q B) ^ k) =
      ∑ C ∈ dark f P, w (mesh f P ∪ C) * (∑ z ∈ C, q (mesh f P ∪ C) z) ^ k := by
  rw [← sum_restore f P (fun B C => w B * (∑ z ∈ C, q B z) ^ k)]
  refine sum_congr rfl fun B _ => ?_
  by_cases h : One f B P <;> simp [lost,h,hk]

theorem sum_here (f : Perm α) (P : Finset α) (F : Finset α → ℝ) :
    ∑ B : Finset α, F B * flag (mesh f P = B) = F (mesh f P) := by
  simp [flag,mul_ite]

end Mott.Wind.Resolvent
