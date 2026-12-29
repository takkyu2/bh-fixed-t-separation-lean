module

public import Sweep.OrbitPrune

/-! # The physical section is met exactly once per traversal of the time stack -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}

open Cylinder

namespace Stack
variable {B₀ B₁ : Stack ι (Fin m) p N M H} {e : Perm (Port p N M)}
  {A₀ : Fin m → Point → Prop} {ε δ : ℝ} {V : Finset Node} {j : Fin m}

variable {G₀ : ℕ → Node → Prop} {D : Node → Prop} {o w : Node} {z₀ : Port p N M}
  {h : ℝ} {f : Port p N M → ℝ}


variable {q l r j₀ a₀ : ℕ}
  {u : Occ (Site L) q} {σ : Toss ι → Wiring q} {Z₀ : Fin q ↪ Port p N M}
  [Fintype ι] [NeZero L] [NeZero m]
  {Q : Finset (Port p N M)} {w₀ : Fin q → ℝ} {t η fee cap : ℝ}


def position (B₀ : Stack ι (Fin m) p N M H) (z : Port p N M) : ℕ :=
  serial z.1 + (B₀.tag z.2).val * ((M+1)*(N+1))

namespace Realized
variable (h₀ : Realized B₀ B₁ e ℓ A₀ u σ C S ε P Z₀)
include h₀

omit [NeZero m] in
theorem first_pos (i : Fin q) : B₀.position (Z₀ i) = 0 := by
  simp [position,(h₀.start_pos i).1,(h₀.start_pos i).2]

theorem next_pos (c : Toss ι) (z : Port p N M)
    (hz : B₀.position z + 1 < week m N M) :
    B₀.position (B₀.machine.run c z) = B₀.position z + 1 := by
  rw [position,position,B₀.clock.phase,h₀.tags z _ ⟨c,rfl⟩]
  split
  next ht =>
    have he : serial z.1 + 1 = (M+1)*(N+1) := by
      rw [ht]; simp [terminal,serial_val]; ring
    rw [position,week,add_right_comm,he,add_comm,← Nat.succ_mul] at hz
    have hj : (B₀.tag z.2).val + 1 < m := Nat.lt_of_mul_lt_mul_right hz
    have hu : (finRotate m (B₀.tag z.2)).val = (B₀.tag z.2).val + 1 := by
      rw [finRotate_apply,← Nat.cast_one (R := Fin m),Fin.val_add,
        Fin.natCast_eq_mk (show 1 < m by omega)]
      exact Nat.mod_eq_of_lt hj
    rw [tick_serial,he,Nat.mod_self,hu,Nat.succ_mul,zero_add,add_right_comm _ _ 1,he,add_comm]
  next ht => rw [serial_tick ht,add_right_comm]

theorem pos_pow (c : Toss ι) (i : Fin q) (hl : l < week m N M) :
    B₀.position ((B₀.machine.run c ^ l) (Z₀ i)) = l := by
  induction l with
  | zero => simpa using h₀.first_pos i
  | succ l ih =>
    have he := ih (by omega)
    rw [pow_succ',Perm.mul_apply,h₀.next_pos _ _ (by rw [he]; exact hl),he]

theorem first_return (c : Toss ι) (i j : Fin q) (hl : l < week m N M)
    (he : (B₀.machine.run c ^ l) (Z₀ i) = Z₀ j) : l = 0 ∧ i = j := by
  have hp := h₀.pos_pow c i hl
  rw [he,h₀.first_pos] at hp
  subst l
  exact ⟨rfl,Z₀.injective he⟩

end Realized
end Stack
end Atlas
end Mott
