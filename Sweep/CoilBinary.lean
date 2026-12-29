module

public import Sweep.CoilTail

/-! # The displacement excess on arbitrary segments by binary subdivision -/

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

def tailsAt (K : Matrix X X ℝ) (s : X → Site L) (R N n : ℕ) (a : ℝ) :=
  ∀ j ≤ N, ∀ k, 2^j + k = n → excursions K s R (2^j) k ≤ (2:ℝ)^j*a

theorem binary_mismatch (hk : Markov K) (hf : Lift K q (location s i) L) (hs : UnitRange K s)
    (hl : 8 ≤ L) (hu : 16*R ≤ L) (ht : tailsAt K s R N n a) (hj : j ≤ N)
    (hn : 2^j + k = n) :
    mismatch K s q i (2^j) k ≤ 9*L*j*(2:ℝ)^j*a := by
  induction j generalizing k with
  | zero => simp [mismatch_one hk hf hs hl]
  | succ j ih =>
    rw [pow_succ,mul_two,add_assoc] at hn
    have he := ht j (by omega) _ hn
    have hh := ih (by omega) hn
    rw [pow_succ,mul_two]
    refine (mismatch_two hk s hu q i _ _).trans ?_
    push_cast
    rw [pow_succ]
    linarith only [hh,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) L)]

theorem binary_excess (hk : Markov K) (hf : Lift K q (location s i) L) (hs : UnitRange K s)
    (hl : 8 ≤ L) (hu : 16*R ≤ L) (ht : tailsAt K s R N n a) (ha : 0 ≤ a)
    (hj : j ≤ N) (hn : 2^j + k = n) :
    spill K q (2^j) k R ≤ (2:ℝ)^j * (9*L*((N:ℝ)+1)*a) := by
  have hh := binary_mismatch hk hf hs hl hu ht hj hn
  have he := ht j hj k hn
  have hw := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j:ℝ) ≤ N)
    (show 0 ≤ (L:ℝ) * 2^j * a by positivity)
  refine (spill_le hk s q i R _ _).trans ?_
  linarith only [hh,hw,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) L),
    show 0 ≤ (L:ℝ)*2^j*a by positivity]

theorem binary_spill (hk : Markov K) (hf : Lift K q (location s i) L) (hs : UnitRange K s)
    (hl : 8 ≤ L) (hu : 16*R ≤ L) (ht : tailsAt K s R N n a) (ha : 0 ≤ a)
    (hj : j ≤ N) (hm : m ≤ 2^j) (hp : 0 < m) (hn : m+k = n) :
    spill K q m k (((j:ℝ)+1)*R) ≤ (m:ℝ) * (9*L*((N:ℝ)+1)*a) := by
  induction j generalizing m k with
  | zero =>
    obtain rfl : m = 1 := by rw [pow_zero] at hm; omega
    simpa using binary_excess hk hf hs hl hu ht ha hj hn
  | succ j ih =>
    have he : ((j+1:ℕ):ℝ)+1 = 1 + ((j:ℝ)+1) := by push_cast; ring
    rw [he,add_mul,one_mul]
    by_cases hh : m ≤ 2^j
    · exact (spill_mono hk _ _ _ (le_add_of_nonneg_left (Nat.cast_nonneg R))).trans
        (ih (by omega) hh hp hn)
    obtain ⟨l,hl'⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hh)
    subst m
    rw [pow_succ,mul_two] at hm
    refine (spill_add hk q (2^j) l k R (((j:ℝ)+1)*R)).trans ?_
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_mul ((2:ℝ)^j) (l:ℝ)]
    have hv := binary_excess hk hf hs hl hu ht ha (j := j) (k := l+k) (by omega) (by omega)
    have hw := ih (m := l) (k := k+2^j) (by omega) (by omega) (by omega) (by omega)
    exact add_le_add hv hw

end Sweep.Chain
