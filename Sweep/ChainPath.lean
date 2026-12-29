module

public import Sweep.ChainShift

/-! # Connected subsets pay for paths once per visited vertex -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {Y : Type} [Fintype Y] {Q L : ℕ} {U : Finset X} {s : X → Site L} {b : Site L → X}

omit [Fintype X] in
theorem path_covered {E : X → X → Prop} {c : X → ℝ} (hc : ∀ z, 0 ≤ c z)
    (he : ∀ a b, E a b → b ∈ U ∧ |u a - u b| ≤ c b)
    (h : Relation.ReflTransGen E x y) :
    ∃ S ⊆ U, (∀ z ∈ S, |u x - u z| ≤ ∑ w ∈ S, c w) ∧ |u x - u y| ≤ ∑ w ∈ S, c w := by
  induction h with
  | refl => exact ⟨∅,empty_subset _,by simp⟩
  | @tail a y _ hay ih =>
    obtain ⟨S,hS,hz,ha⟩ := ih
    by_cases hy : y ∈ S
    · exact ⟨S,hS,hz,hz y hy⟩
    have hf : |u x - u y| ≤ ∑ w ∈ insert y S, c w := by
      rw [sum_insert hy,add_comm]
      exact (abs_sub_le _ (u a) _).trans (add_le_add ha (he _ _ hay).2)
    refine ⟨insert y S,insert_subset (he _ _ hay).1 hS,?_,hf⟩
    intro z h
    rcases mem_insert.mp h with rfl|h
    · exact hf
    exact (hz z h).trans (sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun _ _ _ => hc _))

def Next (K : Matrix X X ℝ) (Q : ℕ) (U : Finset X) (x y : X) :=
  y ∈ U ∧ 1 ≤ Q * (K x y + K y x)

def Connected (K : Matrix X X ℝ) (Q : ℕ) (U : Finset X) (x y : X) :=
  Relation.ReflTransGen (Next K Q U) x y

def fee (K : Matrix X X ℝ) (u : X → ℝ) (y : X) :=
  ∑ x, (K x y + K y x) * (u x - u y)^2

theorem Markov.fee_pos (hk : Markov K) (u : X → ℝ) (y : X) : 0 ≤ fee K u y :=
  sum_nonneg fun _ _ => mul_nonneg (add_nonneg (hk.1 _ _) (hk.1 _ _)) (sq_nonneg _)

theorem sum_fee (K : Matrix X X ℝ) (u : X → ℝ) :
    ∑ x, fee K u x = 2 * energy K u := by
  simp only [fee,add_mul,sum_add_distrib]
  rw [sum_comm (f := fun y x => K x y * (u x - u y)^2)]
  simp_rw [show ∀ x y, K y x * (u x - u y)^2 = K y x * (u y - u x)^2
    from fun x y => by rw [sub_sq_comm]]
  exact (two_mul _).symm

end Sweep.Chain
