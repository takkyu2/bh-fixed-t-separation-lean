module

public import Sweep.CrossRare

/-! # Uniform probability bound for the two comparison errors -/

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


omit [NeZero L] in
theorem defect_rate (hr : ∀ z, S.p z = r) (he : 0 < η) (hp : η ≤ r) (hu : r ≤ 1/2)
    (s : α → Site L) (Q m F : ℕ) :
    (blend ι S).event (fun a => outlier D (r/4096) s Q m a.1 (kept D a) ∨
      ¬openings D s Q m F (marks a.2) a.1) ≤ openingRisk D η s Q m F := by
  let bad := fun a : Toss ι × Toss α => unsafeOpening D η s Q m F a.1
  let missed := fun a : Toss ι × Toss α =>
    ¬briefAt D (kept D a) a.1 F ∨ ¬ordinary (D.run a.1) (marks a.2) F
  refine le_trans ((blend ι S).event_mono ?_) (((blend ι S).event_or bad missed).trans
    (add_le_add ?_ ?_))
  · intro a _ ha
    by_cases h : missed a
    · exact Or.inr h
    obtain ⟨hb,ho⟩ := not_or.mp h
    refine .inl ⟨marks a.2,not_not.mp hb,not_not.mp ho,?_⟩
    rcases ha with ⟨hh,ht⟩|ha
    · refine Or.inl ⟨hh,fun ⟨h₁,h₂⟩ => ht ⟨h₁.trans ?_,h₂⟩⟩
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact Or.inr fun hg => ha ⟨not_not.mp ho,hg⟩
  · rw [Weighted.event_flag,blend,Weighted.paired_eval]
    simp only [bad,Weighted.eval_const,S.total,mul_one]
    exact (Weighted.event_flag _ _).symm.le
  rw [Weighted.event_flag,blend,Weighted.paired_eval]
  refine (fair ι).law.eval_upper (Coins.total _) fun c _ => ?_
  unfold missed kept
  rw [← Weighted.event_flag]
  refine (S.law.event_or _ _).trans ((add_le_add
    (no_long_miss D S hr (he.trans_le hp) (by linarith) c F)
    (long_interval S hr (he.trans_le hp) hu (D.run c) F)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hp) (Nat.cast_nonneg _))) (by positivity)

omit [NeZero L] in
theorem risk_cost (hr : ∀ z, S.p z = r) (he : 0 < η) (hp : η ≤ r) (hu : r ≤ 1/2)
    (s : α → Site L) (Q m F : ℕ) :
    quartError D S r s Q m ≤ (350000 * worst η (univ : Finset α))^2 * openingRisk D η s Q m F ∧
    openError D S s Q m F ≤ gross α^2 * openingRisk D η s Q m F := by
  have ht := defect_rate D S hr he hp hu s Q m F
  have hh : worst r (univ : Finset α) ≤ worst η (univ : Finset α) := by
    have hv : 1/r ≤ 1/η := one_div_le_one_div_of_le he hp
    have := he.trans_le hp
    unfold worst
    gcongr
  constructor
  · exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg (by norm_num)
      (universal_pos (he.trans_le hp) _)) (mul_le_mul_of_nonneg_left hh (by norm_num)) _)
      ((Weighted.event_mono _ (fun _ _ h => Or.inl h)).trans ht) (Weighted.event_nonneg _ _)
      (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left
    ((Weighted.event_mono _ (fun _ _ h => Or.inr h)).trans ht) (sq_nonneg _)

end Mott.Wind.Resolvent
