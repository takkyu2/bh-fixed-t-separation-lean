module

public import Sweep.TraceCycle

/-! # Dyadic trace domination by the symmetric square -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

variable {X : Type} [Fintype X] [DecidableEq X] {A B J P : Matrix X X ℝ} {d : ℝ}


variable (hp : Pᵀ = P) (hd : 0 < d) (he : P * P = d • P)

def StrongSquare (P : Matrix X X ℝ) (k : ℕ) :=
  ∀ A, Commute P A →
    trace (P * A ^ (2^(k+1))) ≤ trace (P * (A*Aᵀ)^(2^k))

def SymmetricPair (P : Matrix X X ℝ) (k : ℕ) :=
  ∀ A B, Commute P A → Commute P B → Aᵀ = A → Bᵀ = B →
    2 * trace (P * (A*B)^(2^k)) ≤ trace (P * A^(2^(k+1))) + trace (P * B^(2^(k+1)))

theorem sym_square (ha : Aᵀ = A) (hb : Bᵀ = B) (hc : Commute P A) (n : ℕ) :
    trace (P * (A * B * (A * B)ᵀ)^n) = trace (P * (A^2 * B^2)^n) := by
  rw [transpose_mul,ha,hb,sq,sq,← Matrix.mul_assoc (A*B) B A,Matrix.mul_assoc A B B,
    ← swap_power hc,← Matrix.mul_assoc A A]

theorem powered (A : Matrix X X ℝ) (k : ℕ) :
    (A ^ 2) ^ (2 ^ k) = A ^ (2 ^ (k+1)) := by
  rw [← pow_mul,pow_succ' (2:ℕ)]

include hp hd he

theorem doubling (k : ℕ) : StrongSquare P k ∧ SymmetricPair P k := by
  induction k with
  | zero =>
    constructor
    · intro A ha
      have h := trace_cs hp hd he A Aᵀ
      rw [transpose_transpose,swap_trace (commute_flip hp ha)] at h
      simp only [Nat.zero_add,pow_one,pow_zero,sq]
      linarith only [h]
    · intro A B _ _ ha hb
      simpa only [ha,hb,Nat.zero_add,pow_one,pow_zero,sq] using trace_cs hp hd he A B
  | succ k ih =>
    constructor
    · intro A ha
      have ht := commute_flip hp ha
      have h := ih.1 (A^2) (ha.pow_right 2)
      rw [powered,transpose_pow,sq (Aᵀ),sq A,Matrix.mul_assoc A A,← Matrix.mul_assoc A Aᵀ Aᵀ,
        swap_power ha,Matrix.mul_assoc (A*Aᵀ)] at h
      have hh := ih.2 (A*Aᵀ) (Aᵀ*A) (ha.mul_right ht) (ht.mul_right ha)
        (by rw [transpose_mul,transpose_transpose]) (by rw [transpose_mul,transpose_transpose])
      rw [swap_power ht A] at hh
      exact h.trans (by linarith only [hh])
    · intro A B ha hb hta htb
      have h := ih.1 (A*B) (ha.mul_right hb)
      rw [sym_square hta htb ha] at h
      have hh := ih.2 (A^2) (B^2) (ha.pow_right _) (hb.pow_right _)
        (by rw [transpose_pow,hta]) (by rw [transpose_pow,htb])
      rw [powered,powered] at hh
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans hh

end Sweep.Current
