module

public import Sweep.PinReceipt

/-! # The difference of outgoing signals is unchanged under a free switch -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


theorem contrast_ne (hs : FlipAt f g a b) (ha : a ∈ B) (hb : b ∈ B)
    (h : coeff f B P x a - coeff f B P x b ≠ 0) :
    coeff f B P x a - coeff f B P x b = coeff g B P x a - coeff g B P x b := by
  have hm : mesh f (insert x P) = B := by
    by_contra hn
    simp [coeff,flag,hn] at h
  obtain ⟨i,hi⟩ := (mem_mesh.mp (show a ∈ mesh f (insert x P) from hm.symm ▸ ha)).arc
  obtain ⟨j,hj⟩ := (mem_mesh.mp (show b ∈ mesh f (insert x P) from hm.symm ▸ hb)).arc
  have hn : i ≠ j := by
    rintro rfl
    exact h (by rw [coeff,coeff,hi.sent_eq,hj.sent_eq,sub_self])
  have he : mesh f (insert x P) = mesh g (insert x P) := by
    ext z; rw [mem_mesh,mem_mesh]; exact hs.live_iff hi hj hn _
  unfold coeff
  rw [he,hi.sent_eq,hj.sent_eq,(hs.arc_fixed hi hj hn).sent_eq,
    (hs.swap.arc_fixed hj hi hn.symm).sent_eq]

theorem contrast (hs : FlipAt f g a b) (ha : a ∈ B) (hb : b ∈ B)
    (P : Finset α) (q : α → ℝ) :
    out f B P q a - out f B P q b = out g B P q a - out g B P q b := by
  simp only [out,← sum_sub_distrib,← mul_sub]
  refine sum_congr rfl fun x _ => congrArg (q x * ·) ?_
  by_cases h : coeff f B P x a - coeff f B P x b = 0
  · by_cases h' : coeff g B P x a - coeff g B P x b = 0
    · exact h.trans h'.symm
    exact (contrast_ne hs.symm ha hb h').symm
  exact contrast_ne hs ha hb h

end Mott.Wind.Resolvent
