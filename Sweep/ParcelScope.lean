module

public import Sweep.ParcelHeight

/-! # A feasible height, number of representatives and spatial radius -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512

open BoxGrid Atlas Atlas.Stack Filter
set_option exponentiation.threshold 4096
variable {g v u x z H L N M m C k a d : ℕ} {ℓ : Layout H} {D ε r μ δ ν : ℝ}

namespace Tower
variable (h : Tower ℓ g v x)
include h


theorem extra (b : ℕ) : x^b + 1 ≤ x^(b+1) := by
  have ht : 2 ≤ x := by have := h.large; omega
  rw [pow_succ]
  exact (Nat.add_le_add_left (show 1 ≤ x^b from pow_pos h.pos _) _).trans
    (by rw [← mul_two]; exact Nat.mul_le_mul_left _ ht)

theorem reach :
    Cylinder.reach (ℓ.b^(raise g*v+1)) (x^(1000*g)) + 1 ≤ x^expn g := by
  have hw : ℓ.b ≤ x := by rw [h.level]; exact Nat.le_self_pow (by have := h.start; omega) _
  have hb := h.base.size
  have ht := h.step
  have hs : 32 ≤ x := by have := h.large; omega
  rw [Cylinder.reach,pow_succ,h.power]
  calc
    _ ≤ x*(x^raise g*x)*x^(1000*g+1) + 1 := by have := h.extra (1000*g); gcongr
    _ = x^(1+(raise g+1)+(1000*g+1)) + 1 := by rw [pow_add x (1+_),pow_add x 1,pow_one,pow_succ x (raise g)]
    _ ≤ x^(1+(raise g+1)+(1000*g+1)+1) := h.extra _
    _ ≤ _ := Nat.pow_le_pow_right h.pos (by unfold expn; omega)

theorem radial :
    (Cylinder.reach (ℓ.b^(raise g*v+1)) (x^(1000*g))+1)*H ≤
      radius ℓ (2*g*v) (x^expn g) := by
  rw [radius,span,mul_comm,show 4*(H*ℓ.b^(2*g*v)) = (4*ℓ.b^(2*g*v))*H by ring]
  have hh : H ≤ 4*ℓ.b^(2*g*v)*H := Nat.le_mul_of_pos_left _ (by have := ℓ.base_pos; positivity)
  exact Nat.mul_le_mul hh (h.reach.trans (Nat.le_succ _))

theorem scope (hm : m ≤ x) (hp : 0 < μ) (ht : ℓ.cost*2 ≤ x*μ^2) :
    Scope ℓ m (2*g*v) (raise g*v) (x^expn g) (x^(1000*g)) x μ := by
  have hu := h.start
  have hg := h.base.size
  have hx := h.pos
  have hd : 2*g*v ≤ ℓ.n := by rw [h.count]; exact Nat.mul_le_mul_right _ (by omega)
  have hy : x ≤ 2^(2*g*v) := by
    rw [h.binary]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  refine ⟨⟨hd,h.base.wide,h.pad,?_,h.rate hy⟩,?_,?_,hx,hp,ht,?_,?_,
    pow_pos hx _,h.radial,h.rapid⟩
  · rw [h.cap]; exact Nat.le_self_pow (by decide) _
  · rw [h.power]; exact hm.trans (Nat.le_self_pow (by omega) _)
  · refine le_trans ?_ (Nat.pow_le_pow_right hx (show 2 ≤ expn g by have := h.ten; omega))
    have hh := h.large
    nlinarith
  · exact (Nat.mul_le_mul_right v (by have := h.step; omega : 2*g ≤ raise g)).trans (Nat.le_succ _)
  exact le_trans (Nat.mul_lt_mul_of_pos_right (by unfold expn; have := h.step; omega) hu) h.tall

end Tower

end Mott.Profile
