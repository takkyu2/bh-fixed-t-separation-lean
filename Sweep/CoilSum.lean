module

public import Sweep.CoilTravel

/-! # Summing over every period with one fixed subinterval length -/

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

variable {q₃ : Axis → X → ℝ} {S : Finset ℕ} {z : ℕ} {d : ℝ} {M : Matrix X X ℝ}

variable {h H N k : ℕ} {F G W : X → X → ℝ → ℝ} {a e : ℝ}

omit [NeZero L] in
theorem tollAt_sum (hk : Markov K) (s : X → Site L) (R : ℕ) (hh : 0 < h) (n : ℕ) :
    ∑ j ∈ range n, tollAt K s R h (j+1) ≤
      (∑ k ∈ range n, excursions K s R h k) / h := by
  simp only [tollAt,← sum_filter,← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  let A := (range n).filter fun j => h ≤ j+1
  have he : Set.InjOn (fun j : ℕ => j+1-h) A := by
    intro j hj k hk he
    have := (mem_filter.mp hj).2
    have := (mem_filter.mp hk).2
    dsimp only at he
    omega
  rw [← sum_image (f := excursions K s R h) he]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => excursions_pos hk _ _ _ _
  intro k hk
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
  have := mem_range.mp (mem_filter.mp hj).1
  exact mem_range.mpr (by omega)

theorem Compare.tollAt_sum (hc : Compare K s b Q) (hk : Markov K) (hs : UnitRange K s)
    (hd : L ≤ 2^D) (hr : 0 < R) (hh : 0 < h) (ha : 0 ≤ a)
    (hf : ∀ m ≤ window Q L, remoteMass K s R m ≤ m * a) :
    ∑ j ∈ range (window Q L), tollAt K s R h (j+1) ≤ spaceCost Q D / R * a := by
  have hp := space_nonneg Q D
  by_cases ht : h ≤ window Q L
  · have hu := (hc.remote_sum hk hs hd hr h).trans (mul_le_mul_of_nonneg_left (hf h ht)
      (by positivity))
    refine (Chain.tollAt_sum hk s R hh _).trans ((div_le_div_of_nonneg_right hu
      (Nat.cast_nonneg h)).trans_eq ?_)
    field_simp
  have hz (j) (hj : j ∈ range (window Q L)) : tollAt K s R h (j+1) = 0 :=
    ite_eq_right (by have := mem_range.mp hj; omega)
  rw [sum_eq_zero hz]
  positivity

def excursionCost (Q D N L R : ℕ) :=
  18 * (L:ℝ) * (N+1:ℝ)^2 * spaceCost Q D / R

theorem Compare.coil_sum (hc : Compare K s b Q) (hk : Markov K) (hs : UnitRange K s)
    (hf : Lift K q (location s i) L) (hd : L ≤ 2^D)
    (hl : 8 ≤ L) (hr : 0 < R) (hu : 16*R ≤ L) (hR : 2*(N+1)*R ≤ L)
    (hn : window Q L ≤ 2^N) (ha : 0 ≤ a)
    (hw : ∀ m ≤ window Q L, remoteMass K s R m ≤ m * a) :
    ∑ j ∈ range (window Q L), |rooted K q j| ≤ excursionCost Q D N L R * a := by
  have he := sum_le_sum (s := range (window Q L)) fun j hj => rooted_toll hk hf hs hl hu hR
    (le_trans (mem_range.mp hj) hn)
  rw [← mul_sum] at he
  unfold toll at he
  rw [sum_comm (t := range (N+1))] at he
  have ht := sum_le_sum (s := range (N+1)) fun j _ =>
    hc.tollAt_sum hk hs hd hr (by positivity : 0 < 2^j) ha hw
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one] at ht
  refine he.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_)
  unfold excursionCost
  ring

end Sweep.Chain
