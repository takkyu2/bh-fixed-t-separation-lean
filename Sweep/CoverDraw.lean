module

public import Sweep.CoverRisk

/-! # Simultaneous arc comparison and covering for iid marks -/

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
theorem cover_rate (hr : ∀ z, S.p z = r) (he : 0 < η) (hp : η ≤ r) (hu : r ≤ 1/2)
    (s : α → Site L) (Q m F : ℕ) :
    (blend ι S).event (fun a => ¬covered D L Q (marks a.2) a.1 ∨
      ¬openings D s Q m F (marks a.2) a.1) ≤ coverRisk D η s Q m F := by
  let bad := fun a : Toss ι × Toss α => unsafeOpening D η s Q m F a.1 ∨ unsafeCover D L Q F a.1
  let missed := fun a : Toss ι × Toss α =>
    ¬briefAt D (kept D a) a.1 F ∨ ¬ordinary (D.run a.1) (marks a.2) F
  refine le_trans ((blend ι S).event_mono ?_) (((blend ι S).event_or bad missed).trans
    (add_le_add ?_ ?_))
  · intro a _ ha
    by_cases h : missed a
    · exact Or.inr h
    obtain ⟨hb,ho⟩ := not_or.mp h
    rcases ha with ha|ha
    · exact .inl (.inr ⟨marks a.2,not_not.mp hb,not_not.mp ho,ha⟩)
    exact .inl (.inl ⟨marks a.2,not_not.mp hb,not_not.mp ho,
      .inr fun hg => ha ⟨not_not.mp ho,hg⟩⟩)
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

end Mott.Wind.Resolvent
