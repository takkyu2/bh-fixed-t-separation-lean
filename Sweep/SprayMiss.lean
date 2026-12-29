module

public import Sweep.SprayRelay

/-! # Loss from cycles that miss every probe -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] [DecidableEq α]

namespace Spray
variable {P Q R B : Finset α} {f : Perm α} {i x : α}

def solo (f : Perm α) (x : α) (y : Toss α) :=
  x ∈ marks y ∧ ∀ z ∈ marks y, f.SameCycle z x → z = x

theorem solo_on (f : Perm α) (x : α) (y : Toss α) :
    solo f x (setBit x true y) ↔ ¬ Live f (marks (setBit x false y)) x := by
  have hp : x ∉ marks (setBit x false y) := by simp [setBit]
  refine ⟨?_,fun h => ⟨(two x y x).mpr (.inl rfl),fun z hz he => ?_⟩⟩
  · rintro ⟨_,hu⟩ ⟨z,hz,he⟩
    exact hp (hu z ((two x y z).mpr (.inr hz)) he ▸ hz)
  exact ((two x y z).mp hz).resolve_right fun hh => h ⟨z,hh,he⟩

variable (D : Spray α)

theorem reach_eq (hs : f.SameCycle i x) : D.reach f i = D.reach f x := by
  refine D.law.eval_congr fun y _ => congrArg flag (propext ⟨?_,?_⟩)
  · rintro ⟨a,ha,h⟩; exact ⟨a,ha,h.trans hs⟩
  · rintro ⟨a,ha,h⟩; exact ⟨a,ha,h.trans hs.symm⟩

theorem unit (f : Perm α) (x : α) : D.reach f x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨D.law.eval_nonneg fun _ _ => flag_nonneg _,?_⟩
  exact (show D.law.event (fun y => Live f (marks y) x) ≤ _ from
    D.law.event_le _).trans_eq D.total

theorem miss_one (f : Perm α) (x : α) :
    D.p x * (1-D.reach f x) ≤ D.law.eval (fun y => flag (solo f x y)) := by
  have ho : D.law.eval (fun _ => 1) = 1 := by rw [Weighted.eval_const,D.total,mul_one]
  unfold reach
  rw [← ho,← Weighted.eval_sub,← Weighted.eval_mul,← D.resample x,
    ← D.resample x (fun y => flag (solo f x y))]
  refine D.law.eval_mono fun y _ => ?_
  have hp : x ∉ marks (setBit x false y) := by simp [setBit]
  have hq : Live f (marks (setBit x true y)) x := ⟨x,by simp [setBit],.rfl⟩
  dsimp only [both]
  rw [flag_one hq,flag_zero (show ¬solo f x (setBit x false y) from fun h => hp h.1),
    solo_on]
  by_cases h : Live f (marks (setBit x false y)) x
  · simp [flag,h]
  rw [flag_one h,flag_zero h]
  nlinarith only [sq_nonneg (D.p x)]

theorem miss (f : Perm α) (x : α) (A : Finset α)
    (ha : ∀ i ∈ A, f.SameCycle i x) :
    (∑ i ∈ A, D.p i) * (1-D.reach f x) ≤ 1 := by
  rw [sum_mul]
  have h (i) (hi : i ∈ A) :
      D.p i * (1-D.reach f x) ≤ D.law.eval (fun y => flag (solo f i y)) := by
    rw [← D.reach_eq (ha i hi)]; exact D.miss_one f i
  refine (sum_le_sum h).trans ?_
  rw [← Weighted.eval_sum D.law A (fun i y => flag (solo f i y))]
  refine (D.law.eval_mono (g := fun _ => 1) ?_).trans_eq (by simp [Weighted.eval_const])
  intro y _
  by_cases he : ∃ i ∈ A, solo f i y
  · obtain ⟨i,hi,h⟩ := he
    rw [sum_eq_single_of_mem i hi,flag_one h]
    intro j hj hn
    exact flag_zero fun hh => hn (h.2 j hh.1 ((ha j hj).trans (ha i hi).symm))
  rw [sum_eq_zero fun i hi => flag_zero fun hh => he ⟨i,hi,hh⟩]
  exact zero_le_one

end Spray
end Mott
