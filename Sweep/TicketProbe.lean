module

public import Sweep.TicketWeight

/-! # Linear tests of a bounded list of ranks in an untruncated configuration -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {S : Type} [Fintype S] [DecidableEq S] {p C k m : ℕ} [NeZero p]
  {A B : Weighted S} {q : Tip S p} {x y : S} {Z : ℝ}
namespace Tip

def probe (q : Tip S p) (C : ℕ) (A : Weighted S) (f : Fin p → ℝ) :=
  ∑ i : Fin C, A.eval (fun x => q.atRank i x f)

omit [DecidableEq S] in
theorem probe_zero (q : Tip S p) (C : ℕ) (A : Weighted S) :
    q.probe C A (fun _ => 0) = 0 := by
  simp [probe,atRank,Weighted.eval_const]

omit [DecidableEq S] in
theorem probe_mul (q : Tip S p) (C : ℕ) (A : Weighted S) (r : ℝ) (f : Fin p → ℝ) :
    q.probe C A (fun i => r * f i) = r * q.probe C A f := by
  simp only [probe,mul_sum,← A.eval_mul,atRank,mul_ite,mul_zero]

omit [DecidableEq S] in
theorem probe_right (q : Tip S p) (C : ℕ) (A : Weighted S) (r : ℝ) (f : Fin p → ℝ) :
    q.probe C A (fun i => f i * r) = q.probe C A f * r := by
  simp only [mul_comm _ r,probe_mul]

omit [DecidableEq S] in
theorem probe_sub (q : Tip S p) (C : ℕ) (A : Weighted S) (f g : Fin p → ℝ) :
    q.probe C A (fun i => f i - g i) = q.probe C A f - q.probe C A g := by
  unfold probe
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← A.eval_sub]
  exact A.eval_congr fun x _ => by simp only [atRank]; split <;> simp

omit [DecidableEq S] in
theorem probe_sum {ι : Type} (q : Tip S p) (C : ℕ) (A : Weighted S)
    (T : Finset ι) (f : ι → Fin p → ℝ) :
    q.probe C A (fun i => ∑ a ∈ T, f a i) = ∑ a ∈ T, q.probe C A (f a) := by
  unfold probe
  rw [sum_comm (s := T)]
  refine sum_congr rfl fun i _ => ?_
  rw [← A.eval_sum T (fun a x => q.atRank i x (f a))]
  exact A.eval_congr fun x _ => by simp only [atRank]; split <;> simp

theorem probe_eval (q : Tip S p) (C : ℕ) (A : Weighted S) (f : Fin p → ℝ) :
    q.probe C A f = A.eval (fun x =>
      ∑ i ∈ univ.filter (fun i => place q.1 i = x ∧ slotNo q.1 i < C), f i) := by
  rw [probe,← A.eval_sum univ (fun (i : Fin C) x => q.atRank i x f)]
  refine A.eval_congr fun x _ => ?_
  simp only [atRank,← sum_filter]
  refine sum_bij (fun i _ => slotAt q.1 x i.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have h := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,place_slotAt h,(slotNo_at h).symm ▸ i.isLt⟩
  · intro i hi j hj he
    have hh := congrArg (slotNo q.1) he
    rw [slotNo_at (mem_filter.mp hi).2,slotNo_at (mem_filter.mp hj).2] at hh
    exact Fin.ext hh
  intro i hi
  obtain ⟨_,hx,hh⟩ := mem_filter.mp hi
  refine ⟨⟨slotNo q.1 i,hh⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · rw [← hx]
    exact ((frame q.1) i).2.isLt
  rw [← hx,slotAt_self]

theorem probe_nonneg (q : Tip S p) (C : ℕ) (A : Weighted S)
    {f : Fin p → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ q.probe C A f := by
  rw [probe_eval]
  exact A.eval_nonneg fun _ _ => sum_nonneg fun i _ => hf i

theorem probe_bound (q : Tip S p) (C : ℕ) (A : Weighted S) (hm : m ≤ k) :
    q.probe C A (fun i => flag (Long k q.2 i)) ≤ q.localMass m A := by
  rw [probe_eval]
  refine A.eval_mono fun x _ => ?_
  rw [census,Marked.count,← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => flag_nonneg _)).trans
    (sum_le_sum fun i _ => flag_mono fun h => long_mono h hm)
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩

end Tip
end Mott
