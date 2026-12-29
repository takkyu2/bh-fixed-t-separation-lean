module

public import Sweep.CrossResult

/-! # A single switch event for all marking densities above a cutoff -/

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

theorem missed_interval (hr : ∀ x, S.p x = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (A : Finset α) (x : α) (k : ℕ) :
    S.law.event (fun y => k < #A ∧ Disjoint (A.erase x) (marks y)) ≤
      Real.exp (-r*k) := by
  by_cases h : k < #A
  · simp only [h,true_and,void_law S hr]
    have h₁ : 1-r ≤ Real.exp (-r) := by linarith only [Real.add_one_le_exp (-r)]
    have h₂ : k ≤ #(A.erase x) := by
      have hh : #A ≤ #(insert x (A.erase x)) :=
        card_le_card fun z hz => by by_cases he : z = x <;> simp [he,hz]
      have := card_insert_le x (A.erase x)
      omega
    refine (pow_le_pow_left₀ (by linarith : 0 ≤ 1-r) h₁ _).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left
      (show (k:ℝ) ≤ #(A.erase x) by exact_mod_cast h₂) hp.le]
  simp [h,Weighted.event_flag,flag,Weighted.eval_const,(Real.exp_pos _).le]

theorem long_interval (hr : ∀ x, S.p x = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (f : Perm α) (k : ℕ) :
    S.law.event (fun y => ¬ordinary f (marks y) k) ≤
      (Fintype.card α:ℝ)^2 * Real.exp (-r*k) := by
  let A := fun z : α × α => shard f {z.1,z.2} z.1
  refine (S.law.event_union univ (fun z y => k < #(A z) ∧
    Disjoint ((A z).erase z.1) (marks y)) ?_).trans ?_
  · intro y _ h
    unfold ordinary at h
    push Not at h
    obtain ⟨x,hx,hk⟩ := h
    obtain ⟨a,b,he,hd⟩ := fragment_pair (shard_in f hx)
    rw [he] at hk hd
    exact ⟨(a,b),mem_univ _,hk,hd⟩
  simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,sq] using
    sum_le_sum (s := univ) fun z _ => missed_interval S hr hp hu (A z) z.1 k


def unsafeOpening (η : ℝ) (s : α → Site L) (Q m F : ℕ) (c : Toss ι) :=
  ∃ P, briefAt D (mesh (D.run c) P) c F ∧ ordinary (D.run c) P F ∧
    (outlier D (η/4096) s Q m c (mesh (D.run c) P) ∨ ¬openGood D s Q m P c)

def openingRisk (η : ℝ) (s : α → Site L) (Q m F : ℕ) :=
  (fair ι).law.event (unsafeOpening D η s Q m F) +
    ((Fintype.card α:ℝ) + (Fintype.card α:ℝ)^2) * Real.exp (-η*F)

omit [NeZero L] in
theorem openingRisk_nn (η : ℝ) (s : α → Site L) (Q m F : ℕ) :
    0 ≤ openingRisk D η s Q m F := add_nonneg (Weighted.event_nonneg _ _) (by positivity)

end Mott.Wind.Resolvent
