module

public import Sweep.WindowShift

/-! # Explicit nested marking rates and integer window lengths -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512


namespace Window

variable {h V X x y : ℝ} {i j k a b c : ℤ}

variable {H L Q m F d : ℕ} {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {u : Cutoffs} {s : α → Site L} {q₃ : Axis → α → ℝ} {η Φ Y : ℝ}

open Sweep.Chain TestSet Spray Mott.Wind.Scale


def coarse (L H : ℕ) := (H:ℝ) / (L:ℝ)^3

def fine (L H : ℕ) := (H:ℝ)^250 / (L:ℝ)^3

def settings (L H : ℕ) : PairSettings where
  n := L^3 / H^60
  k := L^3 / H^220
  Λ := (L:ℝ)^3 * ((H:ℝ)⁻¹)^2
  R := (L:ℝ)^3 * ((H:ℝ)⁻¹)^850
  ρ := ((H:ℝ)⁻¹)^210
  δ := (H:ℝ)^260
  γ := ((L:ℝ)^3)⁻¹ * ((H:ℝ)⁻¹)^28
  e := ((H:ℝ)⁻¹)^12
  b := (H:ℝ)^3

structure Range (L H Q m : ℕ) : Prop where
  large : 4096 ≤ (H:ℝ)
  space : (H:ℝ)^2400 ≤ L
  thin : (L:ℝ)^216 * Real.exp (-(H:ℝ)) ≤ 1
  bound : (Q:ℝ) ≤ H
  positive : 1 ≤ Q
  small : (m:ℝ) ≤ H

namespace Range
variable (g : Range L H Q m)
include g

theorem one : (1:ℝ) ≤ H := by linarith only [g.large]
theorem pos : (0:ℝ) < H := zero_lt_one.trans_le g.one
theorem side : (1:ℝ) ≤ L := (one_le_pow₀ g.one).trans g.space
theorem volume : (0:ℝ) < (L:ℝ)^3 := pow_pos (zero_lt_one.trans_le g.side) _
theorem ample : (H:ℝ)^2400 ≤ (L:ℝ)^3 := g.space.trans (le_self_pow₀ g.side (by decide))

theorem units (hx : (L:ℝ)^3 ≤ X) : Units H ((L:ℝ)^3) X := ⟨g.large,g.volume,hx⟩

theorem step_size (hd : d ≤ 2400) : 0 < L^3 / H^d := by
  have hh : 0 < H := by exact_mod_cast g.pos
  have he := (pow_le_pow_right₀ g.one hd).trans g.ample
  exact Nat.div_pos (by exact_mod_cast he) (by positivity)

theorem step_upper (d : ℕ) :
    ((L^3 / H^d : ℕ):ℝ) ≤ (L:ℝ)^3 * ((H:ℝ)⁻¹)^d := by
  have hp := g.pos
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (L^3) (H^d)

theorem step_lower (hd : d ≤ 2400) :
    (L:ℝ)^3 ≤ 2 * ((L^3 / H^d : ℕ):ℝ) * (H:ℝ)^d := by
  have hh : 0 < H := by exact_mod_cast g.pos
  have hu := g.step_size hd
  have ha : L^3 / H^d < 2 * (L^3 / H^d) := by omega
  have hb := (Nat.div_lt_iff_lt_mul (show 0 < H^d by positivity)).mp ha
  exact_mod_cast hb.le

theorem step_inv (hd : d ≤ 2400) :
    (((L^3 / H^d : ℕ):ℝ))⁻¹ ≤ 2 * (H:ℝ)^d * ((L:ℝ)^3)⁻¹ := by
  have ht : (0:ℝ) < ((L^3 / H^d : ℕ):ℝ) := Nat.cast_pos.mpr (g.step_size hd)
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ ht g.volume,one_mul]
  linarith only [g.step_lower hd]

end Range

end Window

end Mott.Wind.Resolvent
