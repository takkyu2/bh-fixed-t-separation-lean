module

public import Sweep.CancelBudget

/-! # Two different coarse marks rarely occur within the first n steps -/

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


theorem spray_mark (x : α) : S.law.event (fun u => x ∈ marks u) = S.p x := by
  rw [Weighted.event_flag,← S.resample x]
  unfold both
  simp [setBit,flag,Weighted.eval_const]

theorem spray_factor (x : α) (F : Toss α → Prop)
    (hf : ∀ u, F (setBit x true u) ↔ F u) :
    S.law.event (fun u => x ∈ marks u ∧ F u) = S.p x * S.law.event F := by
  rw [Weighted.event_flag,Weighted.event_flag,← Weighted.eval_mul,← S.resample x]
  refine S.law.eval_congr fun u _ => ?_
  simp only [both,Spray.marked,hf]
  by_cases h : F u <;> simp [flag,h,setBit]

theorem spray_pair (h : x ≠ y) :
    S.law.event (fun u => x ∈ marks u ∧ y ∈ marks u) = S.p x * S.p y := by
  rw [← spray_mark S y]
  exact spray_factor S x _ (fun u => by simp [setBit,h.symm])

def collision (f : Perm α) (P : Finset α) (n : ℕ) :=
  ∃ x ∈ P, ∃ j < n, (f^(j+1)) x ∈ P ∧ x ≠ (f^(j+1)) x

theorem collision_law (hr : ∀ x, S.p x = r) (f : Perm α) (n : ℕ) :
    S.law.event (fun u => collision f (marks u) n) ≤ Fintype.card α * (n:ℝ) * r^2 := by
  let A := fun (x : α) (j : ℕ) (u : Toss α) =>
    x ∈ marks u ∧ (f^(j+1)) x ∈ marks u ∧ x ≠ (f^(j+1)) x
  have ha (x : α) (j : ℕ) : S.law.event (A x j) ≤ r^2 := by
    by_cases h : x ≠ (f^(j+1)) x
    · rw [sq,← hr x]
      have he : S.p x * S.p x = S.p x * S.p ((f^(j+1)) x) := by rw [hr,hr ((f^(j+1)) x)]
      rw [he,← spray_pair S h]
      exact S.law.event_mono fun _ _ hu => ⟨hu.1,hu.2.1⟩
    simp [A,h,Weighted.event_flag,flag,Weighted.eval_const,sq_nonneg]
  have he (x) : S.law.event (fun u => ∃ j < n, A x j u) ≤ (n:ℝ) * r^2 := by
    refine (S.law.event_union (range n) (A x) ?_).trans ?_
    · rintro u _ ⟨j,hj,h⟩; exact ⟨j,mem_range.mpr hj,h⟩
    simpa only [sum_const,nsmul_eq_mul,card_range] using
      sum_le_sum (s := range n) fun j _ => ha x j
  refine (S.law.event_union univ (fun x u => ∃ j < n, A x j u) ?_).trans ?_
  · rintro u _ ⟨x,hx,j,hj,h⟩
    exact ⟨x,mem_univ _,j,hj,hx,h⟩
  simpa only [sum_const,nsmul_eq_mul,card_univ,mul_assoc] using
    sum_le_sum (s := univ) fun x _ => he x

end Mott.Wind.Resolvent
