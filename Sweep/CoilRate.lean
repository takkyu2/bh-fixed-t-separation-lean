module

public import Sweep.CoilBinary

/-! # Every closing time is bounded by a sum over the same dyadic distances -/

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

def tollAt (K : Matrix X X ℝ) (s : X → Site L) (R h n : ℕ) :=
  if h ≤ n then excursions K s R h (n-h) / h else 0

def toll (K : Matrix X X ℝ) (s : X → Site L) (R N n : ℕ) :=
  ∑ j ∈ range (N+1), tollAt K s R (2^j) n

omit [NeZero L] in
theorem tollAt_pos (hk : Markov K) (s : X → Site L) (R h n : ℕ) :
    0 ≤ tollAt K s R h n := by
  unfold tollAt
  split
  · exact div_nonneg (excursions_pos hk _ _ _ _) (Nat.cast_nonneg _)
  exact le_rfl

omit [NeZero L] in
theorem toll_pos (hk : Markov K) (s : X → Site L) (R N n : ℕ) : 0 ≤ toll K s R N n :=
  sum_nonneg fun _ _ => tollAt_pos hk _ _ _ _

omit [NeZero L] in
theorem toll_major (hk : Markov K) (s : X → Site L) (R N n : ℕ) :
    tailsAt K s R N n (toll K s R N n) := by
  intro j hj k hn
  have hv := single_le_sum (s := range (N+1)) (f := fun i => tollAt K s R (2^i) n)
    (fun i _ => tollAt_pos hk _ _ _ _) (mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [tollAt,ite_eq_left (by omega : 2^j ≤ n),show n-2^j = k by omega,
    Nat.cast_pow,Nat.cast_ofNat,div_le_iff₀ (by positivity),mul_comm] at hv
  exact hv

theorem rooted_toll (hk : Markov K) (hf : Lift K q (location s i) L) (hs : UnitRange K s)
    (hl : 8 ≤ L) (hu : 16*R ≤ L) (hR : 2*(N+1)*R ≤ L) (hn : n+1 ≤ 2^N) :
    |rooted K q n| ≤ 18 * L * ((N:ℝ)+1) * toll K s R N (n+1) := by
  have hv := binary_spill hk hf hs hl hu (toll_major hk s R N (n+1))
    (toll_pos hk s R N (n+1)) le_rfl hn (by omega) (k := 0) rfl
  have he : 2 * (((N:ℝ)+1)*R) ≤ L := by rw [← mul_assoc]; exact_mod_cast hR
  have hw := spill_closed hk hf he n
  push_cast at hv
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n+1)
  linarith only [hv,hw]

end Sweep.Chain
