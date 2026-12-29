module

public import Sweep.SpraySection

/-! # Short cycles touched by forced or sampled probes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] [DecidableEq α]

namespace Spray
variable {P Q R B : Finset α} {f : Perm α} {i x : α}

variable {q a : ℕ} {σ : Wiring q} {Z : Fin q ↪ α}
    {w : Fin q → ℝ} {c : ℝ}

omit [Fintype α] [DecidableEq α] in
theorem small (he : SectionOf f σ Z) (hw : ∀ i, |w i| ≤ c) (hc : 0 ≤ c) (x : α) :
    ∑ i, |w i| * flag (f.SameCycle x (Z i) ∧ ¬ Long a σ i) ≤ a*c := by
  let A := univ.filter fun i => f.SameCycle x (Z i) ∧ ¬ Long a σ i
  have ha : A.card ≤ a := by
    rcases eq_empty_or_nonempty A with h|⟨i,hi⟩
    · rw [h]; exact Nat.zero_le a
    obtain ⟨hf,hn⟩ := (mem_filter.mp hi).2
    apply le_trans _ (not_lt.mp hn)
    apply card_le_card
    intro j hj
    exact mem_orbit.mpr ((he i j).mp (hf.symm.trans (mem_filter.mp hj).2.1))
  have hu : ∑ i, |w i| * flag (f.SameCycle x (Z i) ∧ ¬ Long a σ i) = ∑ i ∈ A, |w i| := by
    unfold A; rw [sum_filter]
    exact sum_congr rfl fun i _ => by
      by_cases h : f.SameCycle x (Z i) ∧ ¬ Long a σ i <;> simp [flag,h]
  rw [hu]
  exact (sum_le_sum (s := A) fun i _ => hw i).trans
    (by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hc)

omit [Fintype α] [DecidableEq α] in
theorem short_live (he : SectionOf f σ Z) (hw : ∀ i, |w i| ≤ c) (hc : 0 ≤ c)
    (P : Finset α) (a : ℕ) :
    ∑ i, |w i| * flag (Live f P (Z i) ∧ ¬ Long a σ i) ≤ a*c*P.card := by
  let g (i : Fin q) (x : α) := |w i| * flag (f.SameCycle x (Z i) ∧ ¬ Long a σ i)
  have hn (i x) : 0 ≤ g i x := mul_nonneg (abs_nonneg _) (flag_nonneg _)
  have hu (i : Fin q) :
      |w i| * flag (Live f P (Z i) ∧ ¬ Long a σ i) ≤ ∑ x ∈ P, g i x := by
    by_cases h : Live f P (Z i) ∧ ¬ Long a σ i
    · obtain ⟨x,hx,hh⟩ := h.1
      exact le_trans (by unfold g; rw [flag_one h,flag_one ⟨hh,h.2⟩])
        (single_le_sum (f := g i) (fun z _ => hn i z) hx)
    rw [flag_zero h,mul_zero]
    exact sum_nonneg fun z _ => hn i z
  refine (sum_le_sum (s := univ) fun i _ => hu i).trans ?_
  rw [sum_comm]
  exact (sum_le_sum (s := P) fun x _ => small (a := a) he hw hc x).trans_eq (by
    rw [sum_const,nsmul_eq_mul,mul_comm])

end Spray
end Mott
