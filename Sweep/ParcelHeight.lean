module

public import Sweep.ParcelRoom

/-! # A hierarchy of test scales within a physical layout -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512

open BoxGrid Atlas Atlas.Stack Filter
set_option exponentiation.threshold 4096
variable {g v u x z H L N M m C k a d : ℕ} {ℓ : Layout H} {D ε r μ δ ν : ℝ}


def raise (g : ℕ) := (1000*g)*g
def expn (g : ℕ) := 10 * raise g

def choosePlan (g v x : ℕ) (μ : ℝ) : Plan where
  j := 2*g*v
  depth := raise g * v
  n := x^expn g
  r := x^(1000*g)
  l := x
  δ := μ
  η := 1/(x:ℝ)^(10*expn g)
  t := (x:ℝ)^(700*g)
  ξ := μ

def minSize (g : ℕ) := 10000 + 1000*g + 120*(expn g * expn g) + 20*expn g

structure Tower (ℓ : Layout H) (g v x : ℕ) : Prop where
  base : Radix ℓ.b g ℓ.σ
  start : 1 ≤ v
  level : x = ℓ.b^v
  count : ℓ.n = 210*g*v
  tall : 20*expn g*v ≤ ℓ.d
  pad : 33*ℓ.B ≤ H
  floor : minSize g ≤ x
  tile : H ≤ x

namespace Tower
variable (h : Tower ℓ g v x)
include h

theorem large : 10000 ≤ x := by have := h.floor; unfold minSize at this; omega
theorem pos : 0 < x := by have := h.large; omega
theorem realpos : (0:ℝ) < x := by exact_mod_cast h.pos
theorem one : (1:ℝ) ≤ x := by exact_mod_cast h.pos
theorem huge : (10000:ℝ) ≤ x := by exact_mod_cast h.large
theorem step : 1000*g ≤ raise g :=
  Nat.le_mul_of_pos_right _ (by have := h.base.size; omega)
theorem growth : 10000*g ≤ expn g := by unfold expn; have := h.step; omega
theorem ten : 10 ≤ expn g := by have := h.base.size; have := h.growth; omega
theorem amount : 10*expn g ≤ x := by have := h.floor; unfold minSize at this; omega
theorem binary : x = 2^(g*v) := h.level.trans (h.base.exp v)
theorem power (b : ℕ) : ℓ.b^(b*v) = x^b := by rw [h.level,mul_comm,pow_mul]
theorem cap : ℓ.capacity = x^210 := by
  rw [Layout.capacity,h.count,h.binary,← pow_mul]; congr 1; ring
theorem width : x^(20*expn g) ≤ ℓ.sideAt ℓ.d := by
  rw [← h.power]
  exact (Nat.pow_le_pow_right ℓ.base_pos h.tall).trans (Nat.le_mul_of_pos_left _ ℓ.width)

theorem rate {s y : ℕ} (hy : y ≤ 2^s) : 4^s*(y:ℝ) ≤ (ℓ.σ^s)^2 := by
  have he : (y:ℝ) ≤ 2^s := by exact_mod_cast hy
  calc
    _ ≤ (4:ℝ)^s * 2^s := mul_le_mul_of_nonneg_left he (by positivity)
    _ = (8:ℝ)^s := by rw [← mul_pow]; norm_num
    _ ≤ (ℓ.σ^2)^s := pow_le_pow_left₀ (by norm_num) h.base.spatial _
    _ = _ := pow_right_comm _ _ _

theorem rapid : 4^(raise g*v)*((x^(1000*g):ℕ):ℝ) ≤ (ℓ.σ^(raise g*v))^2 := by
  apply h.rate
  rw [h.binary,← pow_mul,raise,show g*v*(1000*g) = 1000*g*g*v by ring]

end Tower

end Mott.Profile
