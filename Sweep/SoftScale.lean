module

public import Sweep.SoftRestore

/-! # One small marking rate accounts for all cycle lengths -/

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


open Spray

variable (S : Spray α)

def removedPower (f : Perm α) (P : Finset α) (q : α → ℝ) :=
  ∑ C ∈ dark f P, cost q C

theorem no_pin (f : Perm α) (x : α) (P : Finset α) :
    Disjoint (loop f x) P ↔ ¬Live f P x := by
  constructor
  · rintro hd ⟨i,hi,he⟩
    exact disjoint_left.mp hd (mem_loop.mpr he.symm) hi
  exact fun h => disjoint_left.mpr fun i hi hp => h ⟨i,hp,(mem_loop.mp hi).symm⟩

theorem missed_lower (f : Perm α) (hC : C ∈ loops f) :
    1 - (∑ x ∈ C, S.p x) ≤ S.law.eval (fun a => flag (Disjoint C (marks a))) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hC
  have he (a : Toss α) :
      flag (Disjoint (loop f x) (marks a)) = 1 - flag (Live f (marks a) x) := by
    rw [no_pin]
    by_cases h : Live f (marks a) x <;> simp [flag,h]
  simp only [he,Weighted.eval_sub,Weighted.eval_const,total,mul_one]
  exact sub_le_sub le_rfl (hit_le S f x)

theorem charge_all {e : ℝ} (he : ∑ x, S.p x ≤ e) (f : Perm α) (q : α → ℝ) :
    (1-e) * self q f ≤ S.law.eval (fun a => removedPower f (marks a) q) := by
  have hh (a : Toss α) :
      removedPower f (marks a) q = ∑ C ∈ loops f, flag (Disjoint C (marks a)) * cost q C := by
    simp [removedPower,dark,sum_filter,flag,ite_mul]
  simp only [self,hh,mul_sum,Weighted.eval_sum,Weighted.eval_right]
  refine sum_le_sum fun C hc => mul_le_mul_of_nonneg_right ?_ (cost_nonneg _ _)
  refine le_trans (sub_le_sub le_rfl ?_) (missed_lower S f hc)
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun x _ _ => (S.bounds x).1)).trans he

def renewal (q : α → ℝ) :=
  (blend ι S).eval fun a => kernelEnergy D S (kept D a) q

theorem renewal_eq (hs : Covers D S) (q : α → ℝ) :
    renewal D S q =
      (blend ι S).eval fun a =>
        arcPower (D.run a.1) (marks a.2) q + 2 * removedPower (D.run a.1) (marks a.2) q := by
  simpa only [one_mul] using! all_second D S hs (fun _ => 1) (fun _ => q)

theorem single_rate {e : ℝ} (hs : Covers D S) (he : ∑ x, S.p x ≤ e) (q : α → ℝ) :
    2 * (1-e) * (fair ι).law.eval (fun c => self q (D.run c)) ≤ renewal D S q := by
  rw [renewal_eq D S hs,blend,Weighted.paired_eval,← Weighted.eval_mul]
  refine Weighted.eval_mono _ fun c _ => ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (charge_all S he (D.run c) q) zero_le_two).trans ?_
  rw [← Weighted.eval_mul]
  exact Weighted.eval_mono _ fun _ _ => le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

theorem sparse_bound {T : Finset α} (ht : ∀ c, transversal (D.run c) T)
    {J : ℕ} (hJ : T.card ≤ 2^J) (q : α → ℝ) :
    ((fair ι).law.eval fun c => self q (D.run c)) ≤ renewal D (scale T J) q := by
  have he : ∑ x, (scale T J).p x ≤ 1/2 := by
    rw [volume,univ_inter,div_le_iff₀ (by positivity)]
    have hh : (T.card:ℝ) ≤ 2^J := by exact_mod_cast hJ
    linarith
  simpa only [show (2:ℝ) * (1-1/2) = 1 by norm_num,one_mul] using
    single_rate D _ (scale_covers D ht J) he q

end Mott.Wind.Resolvent
