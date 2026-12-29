module

public import Sweep.PrefixSelected

/-! # Distinct prefixes marked at both ends inject into the auxiliary arc power -/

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
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}



variable {Λ e δ₀ : ℝ}

variable {γ E : ℝ}


omit [Fintype α] in
theorem selected_unique (h : selected f P x k) (h' : selected f P x l) : k = l := by
  rcases lt_trichotomy k l with hh|hh|hh
  · exact (h'.2.2 _ (Nat.succ_pos k) hh h.2.1).elim
  · exact hh
  exact (h.2.2 _ (Nat.succ_pos l) hh h'.2.1).elim

theorem selected_arc (h : selected f P x k) (q : α → ℝ) :
    flow q (shard f P x) = pathSum f q x k := by
  have ht : f.symm ((f^(k+1)) x) = (f^k) x := by rw [pow_succ',Perm.mul_apply,symm_apply_apply]
  have hh : Arrival f P x ((f^(k+1)) x) := ⟨h.2.1,by rw [ht]; exact h.2.2.arc h.1⟩
  rw [← shard_flow f h.1,(next_arrival f h.1).unique hh,← entry_eq (f := f) rfl h.2.1,entry,ht]
  exact path_signal h.1 h.2.2 q

def sampledBill (f : Perm α) (q : α → ℝ) (n : ℕ) (x : α) (P : Finset α) :=
  ∑ k ∈ (range n).filter (Reach f {x} x), flag (selected f P x k) * pathSum f q x k ^ 2

theorem sampled_le (f : Perm α) (q : α → ℝ) (n : ℕ) (P : Finset α) :
    ∑ x, sampledBill f q n x P ≤ arcPower f P q := by
  rw [shard_sum,← sum_subset (subset_univ P) (f := fun x => sampledBill f q n x P) ?_]
  · refine sum_le_sum fun x _ => ?_
    by_cases hv : ∃ k, selected f P x k
    · obtain ⟨k,hk⟩ := hv
      by_cases hh : k < n
      · rw [sampledBill,sum_eq_single_of_mem k
          (mem_filter.mpr ⟨mem_range.mpr hh,reach_single hk.1 hk.2.2⟩),flag_one hk,one_mul,
          selected_arc hk]
        intro i _ hn
        rw [flag_zero (fun h => hn (selected_unique h hk)),zero_mul]
      refine le_trans (le_of_eq (sum_eq_zero fun i hi => ?_)) (sq_nonneg _)
      rw [flag_zero (fun h => hh (selected_unique h hk ▸ mem_range.mp (mem_filter.mp hi).1)),zero_mul]
    push Not at hv
    simp only [sampledBill,flag_zero (hv _),zero_mul,sum_const_zero,sq_nonneg]
  intro x _ hx
  exact sum_eq_zero fun k _ => by rw [flag_zero (fun h => hx h.1),zero_mul]

theorem sampled_lower (hr : ∀ x, S.p x = r) (hp : 0 < r) (hu : r ≤ 1)
    (hn : (n:ℝ)*r ≤ 1/2) (f : Perm α) (q : α → ℝ) (x : α) :
    r^2/2 * leadBill f q n x ≤ S.law.eval (fun u => sampledBill f q n x (marks u)) := by
  simp only [leadBill,sampledBill,mul_sum,Weighted.eval_sum,Weighted.eval_right,
    ← Weighted.event_flag]
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  obtain ⟨hk,hh⟩ := mem_filter.mp hk
  exact selected_rate S hr hp hu ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (mem_range.mp hk).le) hp.le).trans hn) hh

end Mott.Wind.Resolvent
