module

public import Sweep.GeoFlow

/-! # Extending a finite path without changing its past -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

open Sweep.Bits
variable {S : Type} {A : S → Finset S} {f : ℕ → S} {u : S} {i j k n : ℕ}

variable [DecidableEq S] {C : Finset (Finset S)}
variable {x y z : S}

def appendAt (f : ℕ → S) (i : ℕ) (y : S) (j : ℕ) := if j ≤ i then f j else y

omit [DecidableEq S] in
theorem old (h : j ≤ i) : appendAt f i y j = f j := ite_eq_left h

omit [DecidableEq S] in
theorem last (f : ℕ → S) (i : ℕ) (y : S) : appendAt f i y (i+1) = y :=
  ite_eq_right (by omega)

omit [DecidableEq S] in
theorem same_past (h : j ≤ i+1) : past (appendAt f i y) j = past f j := by
  rw [past,past]
  apply List.map_congr_left
  intro k hk
  exact old (by simp at hk; omega)

omit [DecidableEq S] in
theorem extended (h : Route A f n) (hy : y ∈ A (f n)) (he : y ∉ past f (n+1)) :
    Route A (appendAt f n y) (n+1) := by
  have hh (i : ℕ) (hi : i ≤ n) : f i ≠ y := fun e => he (past_mem.mpr ⟨i,by omega,e⟩)
  constructor
  · intro i hi
    rw [old (by omega : i ≤ n)]
    rcases eq_or_ne i n with rfl|hi'
    · rwa [last]
    rw [old (by omega : i+1 ≤ n)]
    exact h.moves _ (by omega)
  intro i hi j hj eq
  unfold appendAt at eq
  split_ifs at eq with h₁ h₂ h₂
  · exact h.inj _ h₁ _ h₂ eq
  · exact (hh i h₁ eq).elim
  · exact (hh j h₂ eq.symm).elim
  omega

theorem shortest_iff : Shortest A C x (appendAt f n y) (n+1) ↔
    Shortest A C x f n ∧ (Layer A C x (n+1) y ∧ Joined A C (f n) y) := by
  constructor
  · intro h
    refine ⟨⟨fun i hi => ?_,fun i hi => ?_⟩,?_,?_⟩
    · simpa only [old hi] using h.level i (by omega)
    · simpa only [old hi,old hi.le] using h.path i (by omega)
    · simpa only [last] using h.level (n+1) le_rfl
    · simpa only [old le_rfl,last] using h.path n (by omega)
  rintro ⟨h,hl,hj⟩
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · by_cases he : i = n+1
    · rwa [he,last]
    rw [old (by omega : i ≤ n)]
    exact h.level _ (by omega)
  by_cases he : i = n
  · rwa [he,last,old le_rfl]
  rw [old (by omega : i ≤ n),old (by omega : i+1 ≤ n)]
  exact h.path _ (by omega)

theorem tariff_step (A : S → Finset S) (f : ℕ → S) (n : ℕ) (y : S) :
    tariff A (appendAt f n y) (n+1) = tariff A f n * pay A y (past f (n+1)) := by
  rw [tariff,prod_range_succ,last,same_past le_rfl,tariff]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have h : i+1 ≤ n := mem_range.mp hi
  rw [old h,same_past (by omega : i+1 ≤ n+1)]

variable [Fintype S]

theorem reward_step (A : S → Finset S) (x : S) (f : ℕ → S) (n : ℕ) (y : S)
    (C : Finset (Finset S)) : reward A x (appendAt f n y) (n+1) C =
      reward A x f n C * flow A C x n (f n) y := by
  have he : share A x (appendAt f n y) (n+1) C =
      share A x f n C * fraction A C x n y := by
    rw [share,prod_range_succ,last,share]
    congr 1
    exact prod_congr rfl fun i hi => by rw [old (show i+1 ≤ n from mem_range.mp hi)]
  simp only [reward,shortest_iff,he,flow]
  split_ifs <;> first | rfl | simp_all

theorem no_repeat (he : y ∈ past f (n+1)) (A : S → Finset S) (x : S)
    (C : Finset (Finset S)) : reward A x (appendAt f n y) (n+1) C = 0 := by
  refine ite_eq_right fun h => ?_
  obtain ⟨i,hi,he⟩ := past_mem.mp he
  have hh := h.route.inj i hi.le (n+1) le_rfl (by
    rw [last,old (by omega : i ≤ n),he])
  omega

end Sweep.Geo
