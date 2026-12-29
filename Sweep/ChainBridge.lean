module

public import Sweep.ChainLattice

/-! # Closed-walk quantization with the cyclic averaging factor retained -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

variable {q : X → ℝ} {F G : ℝ → ℝ}

variable {p : X → ℝ}

theorem walk_abs (hk : Markov K) (q : X → ℝ) (n : ℕ) (x y : X) (F : ℝ → ℝ) :
    |walk K q n x y F| ≤ walk K q n x y (fun a => |F a|) := by
  rw [abs_le]
  refine ⟨neg_le.mp ?_,walk_mono hk _ _ _ _ (fun a => le_abs_self _)⟩
  have hh := walk_mono hk q n x y (F := fun a => (-1)*F a) (G := fun a => |F a|)
    fun _ => by rw [neg_one_mul]; exact neg_le_abs _
  rwa [walk_smul,neg_one_mul] at hh

def bridge (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) :=
  ∑ x, walk K q n x x (fun a => a^2)

theorem Lift.closed (h : Lift K q p L) (hk : Markov K) (n : ℕ) :
    L * |∑ x, walk K q n x x (fun a => a)| ≤ bridge K q n := by
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg L)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left (walk_abs hk _ _ _ _ _)
    (Nat.cast_nonneg L)).trans ?_
  rw [← walk_smul]
  refine h.mono hk fun a ha => ?_
  rcases ha.turn with rfl|hh
  · simp
  exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans_eq (by rw [← sq,sq_abs])

theorem Lift.zero (h : Lift K q p L) (hk : Markov K) (hn : n < L) :
    ∑ x, walk K q n x x (fun a => a) = 0 := by
  refine sum_eq_zero fun x _ => ?_
  have hf (a) (ha : Fits p L n x x a) : a = 0 := ha.turn.resolve_right
    (not_le_of_gt (ha.1.trans_lt (Nat.cast_lt.mpr hn)))
  rw [← walk_const K q n x x]
  exact le_antisymm (h.mono hk fun a ha => (hf a ha).le) (h.mono hk fun a ha => (hf a ha).ge)

variable [DecidableEq X]

def rooted (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) :=
  (∑ x, q x * (K * slow K ^ n) x x)/2

theorem Lift.rooted_bound (h : Lift K q p L) (hk : Markov K) (n : ℕ) :
    L * (n+1:ℝ) * |rooted K q n| ≤ bridge K q (n+1) := by
  have ht := h.closed hk (n+1)
  rw [first_identity,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n+1:ℝ)/2)] at ht
  rw [rooted,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [ht]

theorem Lift.rooted_zero (h : Lift K q p L) (hk : Markov K) (hn : n+1 < L) :
    rooted K q n = 0 := by
  have ht := h.zero hk hn
  rw [first_identity] at ht
  rw [rooted,(mul_eq_zero.mp ht).resolve_left (by positivity),zero_div]

end Sweep.Chain
