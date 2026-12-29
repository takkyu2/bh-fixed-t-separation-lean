module

public import Sweep.RidgeGate

/-! # Summing distant-point tests jointly in age and period -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self ringSep ringSep_triangle)
variable {R D t l r : ℕ} {i : Axis} {q : X → ℝ} {v₀ : Site L → ℝ}

variable [DecidableEq X]

variable {q₃ : Axis → X → ℝ}

variable {k h H : ℕ} {e c B : ℝ}

theorem periods {S : Finset ℕ} {T W : ℕ} {f : ℕ → ℕ → ℝ}
    (ht : ∀ n ∈ S, n ≤ T) (hw : ∀ n ∈ S, n ≤ W)
    (hp : ∀ j k, 0 ≤ f j k) (hz : ∀ k, f 0 k = 0) :
    (∑ n ∈ S, ∑ j ∈ range n, f j (n-j)) ≤ ∑ j ∈ range T, ∑ k ∈ range W, f j k := by
  have hh (n : ℕ) (hn : n ∈ S) : (∑ j ∈ range n, f j (n-j)) =
      ∑ j ∈ range T, if j < n then f j (n-j) else 0 := by
    rw [← sum_filter,show (range T).filter (fun j => j < n) = range n from by
      ext j
      simp only [mem_filter,mem_range]
      have := ht n hn
      omega]
  rw [sum_congr rfl hh,sum_comm]
  refine sum_le_sum fun j _ => ?_
  by_cases he : j = 0
  · simp [he,hz]
  rw [← sum_filter]
  let U := S.filter fun n => j < n
  have hi : Set.InjOn (fun n : ℕ => n-j) U := by
    intro n hn m hm hnm
    have h₁ := (mem_filter.mp hn).2
    have h₂ := (mem_filter.mp hm).2
    dsimp only at hnm
    omega
  rw [← sum_image (f := f j) hi]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hp _ _
  intro k hk
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
  have h₀ := (mem_filter.mp hn).2
  exact mem_range.mpr (by have := hw n (mem_filter.mp hn).1; omega)

theorem Compare.far_sum (h : Compare K s b Q) (hk : Markov K) (hs : UnitRange K s)
    (hd : L ≤ 2^D) (hr : 0 < R) {g : X → ℝ} (hg : ∀ x, 0 ≤ g x)
    {S : Finset ℕ} {T : ℕ} (ht : ∀ n ∈ S, n ≤ T) (hw : ∀ n ∈ S, n ≤ window Q L) :
    (∑ n ∈ S, ∑ j ∈ range n, distant K s R g j (n-j)) ≤
      T * (spaceCost Q D / R * (2 * ∑ x, g x)) := by
  refine (periods ht hw (distant_pos hk s R hg) (distant_zero K s R g)).trans ?_
  exact (sum_le_sum fun j _ => h.distant_sum hk hs hd hr hg j).trans_eq
    (by rw [sum_const,nsmul_eq_mul,card_range])

end Sweep.Chain
