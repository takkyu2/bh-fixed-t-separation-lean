module

public import Sweep.ParcelInner
public import Sweep.ParcelDepth

/-! # Fitting the two nested geometric constructions into one layout -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512

open BoxGrid Atlas Atlas.Stack Filter
set_option exponentiation.threshold 4096
variable {g v u x z H L N M m C k a d : ℕ} {ℓ : Layout H} {D ε r μ δ ν : ℝ}


theorem Prepared.increase (e : Prepared ℓ g x m M C a μ ν ε) (hx : x ≤ z) :
    Prepared ℓ g z m M C a μ ν ε := by
  have h := e.move ℓ.height hx
  exact ⟨h.large,h.tile,h.tags,h.rows,h.clip,h.length,h.positive,h.small,h.fee,h.all,h.rare,
    h.cost,h.budget⟩

structure TwinScale (g u v : ℕ) : Prop where
  scale : 4096 ≤ g
  pos : 1 ≤ v
  low : expn g*v ≤ u
  high : u ≤ 2*expn g*v

namespace TwinScale
variable (s : TwinScale g u v)
include s

theorem large : 10000*g ≤ expn g := by
  have hr : 1000*g ≤ raise g := Nat.le_mul_of_pos_right _ (by have := s.scale; omega)
  unfold expn; omega

theorem long : 204 ≤ 20*expn g := by have := s.large; have := s.scale; omega

theorem order : v ≤ u :=
  (Nat.le_mul_of_pos_left _ (by have := s.long; omega : 0 < expn g)).trans s.low

theorem split : 210*g*v ≤ 20*expn g*u :=
  Nat.mul_le_mul (by have := s.large; omega) s.order

theorem high_power (ℓ : Layout H) :
    ℓ.b^(20*expn g*u) ≤ (ℓ.b^v)^(40*(expn g*expn g)) := by
  rw [← pow_mul,show v * (40*(expn g*expn g)) = 20*expn g*(2*expn g*v) by ring]
  exact Nat.pow_le_pow_right ℓ.base_pos (Nat.mul_le_mul_left _ s.high)

theorem mid (h : Climb ℓ g u z L) (hx : x = ℓ.b^v) (e : Prepared ℓ g x m M C a μ ν ε) :
    Tower (ℓ.resize s.split) g v x :=
  ⟨h.radix,s.pos,hx,rfl,Nat.mul_le_mul_left _ s.order,h.pad,e.large,e.tile⟩

theorem level (h : Climb ℓ g u z L) (hx : x = ℓ.b^v) : x ≤ z := by
  rw [hx,h.level]; exact Nat.pow_le_pow_right ℓ.base_pos s.order

theorem depth (h : Climb ℓ g u z L) : 2*g*v ≤ ℓ.n := by
  rw [h.depth]
  exact Nat.mul_le_mul (by omega) s.order

theorem step : 204*u ≤ 20*expn g*u := Nat.mul_le_mul_right _ s.long

theorem top (h : Climb ℓ g u z L) (hx : x = ℓ.b^v)
    (e : Prepared ℓ g x m M C a μ ν ε) : Tower ℓ g u z := h.supports (e.large.trans (s.level h hx))

end TwinScale

theorem twin_div (hg : 4096 ≤ g) (hu : expn g ≤ u) : TwinScale g u (u/expn g) := by
  have he : 0 < expn g := by unfold expn raise; positivity
  have hp : 1 ≤ u/expn g := Nat.one_le_div_iff he |>.mpr hu
  refine ⟨hg,hp,Nat.mul_div_le _ _,?_⟩
  rw [Nat.mul_assoc]
  have ht : expn g ≤ expn g * (u/expn g) := Nat.le_mul_of_pos_right _ hp
  have := Nat.div_add_mod u (expn g)
  have := Nat.mod_lt u he
  omega

end Mott.Profile
