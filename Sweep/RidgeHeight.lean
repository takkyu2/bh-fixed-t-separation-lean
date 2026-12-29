module

public import Sweep.RidgeCircle

/-! # The local potential agrees modulo the period with the lifted displacement -/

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

def location (s : X → Site L) (i : Axis) (x : X) : ℝ := (s x i).val

def height (s : X → Site L) (i : Axis) (y x : X) : ℝ := altitude (s y i) (s x i)

omit [Fintype X] in
theorem height_dist (s : X → Site L) (i : Axis) (y x z : X) :
    |height s i y z - height s i y x| ≤ separation (s x) (s z) := by
  have hx := alt_diff (s x i) (s y i) (s z i)
  have hz := alt_diff (s z i) (s y i) (s x i)
  rw [Mott.Circle.dist_symm (s z i) (s x i)] at hz
  have he : ringSep (s x i) (s z i) ≤ separation (s x) (s z) := Mott.Chime.ring_le _ _ _
  unfold height
  rw [abs_sub_le_iff]
  constructor <;> apply sub_le_iff_le_add.mpr <;> exact_mod_cast (by omega)

omit [Fintype X] in
theorem height_local (s : X → Site L) (i : Axis)
    (hx : 8 * separation (s y) (s x) ≤ L) :
    ∃ k : ℤ, height s i y x =
      location s i x - location s i y + ((L/4:ℕ):ℝ) + L*k := by
  have he : ringSep (s y i) (s x i) ≤ separation (s y) (s x) := Mott.Chime.ring_le _ _ _
  obtain ⟨k,hk⟩ := alt_value (s y i) (s x i) (by omega)
  rw [show (L:ℤ)/4 = ((L/4:ℕ):ℤ) by omega] at hk
  refine ⟨k,?_⟩
  have heq := congrArg (fun a : ℤ => (a:ℝ)) hk
  push_cast at heq
  exact heq

omit [Fintype X] in
theorem height_eq {z : X} {e : ℝ} (hx : 8 * separation (s y) (s x) ≤ L)
    (hz : 8 * separation (s y) (s z) ≤ L) (hn : 2*n < L)
    (hd : separation (s x) (s z) ≤ n) (hf : Fits (location s i) L n x z e) :
    e = height s i y z - height s i y x := by
  obtain ⟨a,ha⟩ := height_local s i hx
  obtain ⟨b,hb⟩ := height_local s i hz
  obtain ⟨he,c,hc⟩ := hf
  have ht : e - (height s i y z - height s i y x) = (L:ℝ) * ((c-b+a:ℤ):ℝ) := by
    push_cast
    linarith only [ha,hb,hc]
  by_cases hu : c-b+a = 0
  · rw [hu,Int.cast_zero,mul_zero] at ht
    exact sub_eq_zero.mp ht
  have hh := (abs_sub _ _).trans (add_le_add he ((height_dist s i y x z).trans (Nat.cast_le.mpr hd)))
  rw [ht,abs_mul,Nat.abs_cast] at hh
  have hw := le_mul_of_one_le_right (Nat.cast_nonneg L)
    (show (1:ℝ) ≤ |((c-b+a:ℤ):ℝ)| by exact_mod_cast Int.one_le_abs hu)
  linarith only [hh,hw,show (2:ℝ)*n < L by exact_mod_cast hn]

end Sweep.Chain
