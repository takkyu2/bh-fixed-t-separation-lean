module

public import Sweep.WitnessFirst

/-! # Reduction of missed winding to the energy of the restricted field -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet




theorem pieces_mean (hr : ∀ i, S.p i = r) (hp : 0 < r)
    (hd : ∀ C ∈ loops f, flow q C ≠ 0 → #C ≤ F) :
    self q f ≤ (F*r+1:ℝ) * draw S univ (pieces f q) := by
  rw [draw_full]
  simp only [one_sum,Weighted.eval_sum,mul_sum]
  refine sum_le_sum fun C hc => ?_
  have ht := S.law.eval_nonneg (f := fun y => oneBill f q C (marks y)) (fun _ _ => bill_pos _ _ _ _)
  change flow q C ^ 2 ≤ _
  by_cases hn : flow q C = 0
  · rw [hn,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) ht
  exact (one_mean S hr hp hc q).trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd C hc hn)) hp.le) le_rfl) ht)

omit [NeZero L] [Fintype ι] in
theorem field_cap (hq : ∀ x, |q x| ≤ 1) (η : ℝ) (s : α → Site L) (Q m F : ℕ)
    (a : Toss ι × Toss α) (x : α) : |darkField D η s Q m F a q x| ≤ 1 := by
  unfold darkField
  split
  · exact hq x
  simp

omit [NeZero L] [Fintype ι] in
theorem field_length (η : ℝ) (s : α → Site L) (Q m F : ℕ) (a : Toss ι × Toss α)
    (q : α → ℝ) (C : Finset α) (hc : C ∈ loops (D.run a.1))
    (hn : flow (darkField D η s Q m F a q) C ≠ 0) : #C ≤ F := by
  obtain ⟨x,hx,ht⟩ := exists_ne_zero_of_sum_ne_zero hn
  unfold darkField at ht
  split at ht
  · rename_i h
    have hb : briefAt D (kept D a) a.1 F :=
      by_contra fun hu => h.1.1 (.inr (.inl hu))
    rw [← identify hc hx]
    exact hb x h.1.2
  exact (ht rfl).elim

omit [NeZero L] [Fintype ι] in
theorem field_removed (a : Toss ι × Toss α) (ha : ¬unsafeSample D η s Q m F a)
    (q : α → ℝ) :
    removedPower (D.run a.1) (marks a.2) q =
      self (darkField D η s Q m F a q) (D.run a.1) := by
  rw [removedPower,dark,sum_filter]
  refine sum_congr rfl fun C hc => ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  change (if Disjoint _ _ then flow _ _ ^ 2 else 0) = flow _ _ ^ 2
  rw [field_same D a (own _ x) (Subset.refl _)]
  simp only [no_pin,darkRoot]
  by_cases h : flow q (loop (D.run a.1) x) = 0
  · simp [h]
  by_cases hh : Live (D.run a.1) (marks a.2) x <;> simp [h,ha,kept,hh]

theorem removed_rough (f : Perm α) (P : Finset α) (hq : ∀ x, |q x| ≤ 1) :
    removedPower f P q ≤ 2*48019^2*(Fintype.card α:ℝ)^5 := by
  refine le_trans ?_ (pieces_rough f P hq)
  rw [pieces_eq]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

end Mott.Wind.Resolvent
