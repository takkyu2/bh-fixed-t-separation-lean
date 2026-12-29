module

public import Sweep.ChainJet

/-! # Quantization on a torus for the actual directed steps -/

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

def Lift (K : Matrix X X ℝ) (q h : X → ℝ) (L : ℕ) :=
  ∀ x y, 0 < K x y → |q x| ≤ 1 ∧ ∃ i : ℤ, q x = h y - h x + L * (i:ℝ)

def Fits (h : X → ℝ) (L n : ℕ) (x y : X) (a : ℝ) :=
  |a| ≤ n ∧ ∃ i : ℤ, a = h y - h x + L * (i:ℝ)

variable {p : X → ℝ}

omit [Fintype X] in
theorem Fits.extend (h : Fits p L n x y a) : Fits p L (n+1) x y a :=
  ⟨h.1.trans (Nat.cast_le.mpr (Nat.le_succ n)),h.2⟩

omit [Fintype X] in
theorem Lift.add (h : Lift K q p L) {z : X} (hx : 0 < K x z) (ht : Fits p L n z y a) :
    Fits p L (n+1) x y (q x + a) := by
  obtain ⟨hp,i,hi⟩ := h x z hx
  obtain ⟨ha,j,hj⟩ := ht
  refine ⟨(abs_add_le _ _).trans (by push_cast; linarith only [ha,hp]),i+j,?_⟩
  rw [hi,hj,Int.cast_add]
  ring

theorem Lift.mono (h : Lift K q p L) (hk : Markov K)
    (hf : ∀ a, Fits p L n x y a → F a ≤ G a) :
    walk K q n x y F ≤ walk K q n x y G := by
  induction n generalizing x F G with
  | zero =>
    rw [walk,walk]
    split
    · subst y; exact hf 0 ⟨by simp,0,by simp⟩
    exact le_rfl
  | succ n ih =>
    rw [walk,walk]
    refine div_le_div_of_nonneg_right (add_le_add (ih fun a ht => hf a ht.extend)
      (sum_le_sum fun z _ => ?_)) zero_le_two
    rcases (hk.1 x z).eq_or_lt with hz|hz
    · rw [← hz,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (ih fun a ht => hf (q x + a) (h.add hz ht)) hz.le

omit [Fintype X] in
theorem Fits.turn (h : Fits p L n x x a) : a = 0 ∨ (L:ℝ) ≤ |a| := by
  obtain ⟨_,i,hi⟩ := h
  rw [sub_self,zero_add] at hi
  by_cases hi' : i = 0
  · left; simp [hi,hi']
  right
  rw [hi,abs_mul,Nat.abs_cast]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast Int.one_le_abs hi')

end Sweep.Chain
