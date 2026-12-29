module

public import Sweep.ParcelRadial

/-! # Reserving the pins and the cost of the signed probe -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512

open BoxGrid Atlas Atlas.Stack Filter
set_option exponentiation.threshold 4096
variable {g v u x z H L N M m C k a d : ℕ} {ℓ : Layout H} {D ε r μ δ ν : ℝ}


structure Prepared (ℓ : Layout H) (g x m M C a : ℕ) (μ ν ε : ℝ) : Prop where
  large : minSize g ≤ x
  tile : H ≤ x
  tags : m ≤ x
  rows : M+1 ≤ x
  clip : C ≤ x
  length : a ≤ x
  positive : 0 < μ
  small : μ ≤ 1
  fee : 1/(x:ℝ) ≤ μ
  all : 1/(x:ℝ) ≤ ν
  rare : 1/(x:ℝ) ≤ ε^15
  cost : ℓ.cost * 2 ≤ x*μ^2
  budget : Stack.budget ℓ m M μ ≤ x*μ^2

theorem Prepared.move {w d : ℕ} (e : Prepared ℓ g x m M C a μ ν ε) (hd : w ≤ d)
    (hx : x ≤ z) :
    Prepared (ℓ.resize hd) g z m M C a μ ν ε := by
  have he : 0 < x := lt_of_lt_of_le ℓ.width e.tile
  have hz : 1/(z:ℝ) ≤ 1/(x:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hx)
  have hw := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (sq_nonneg μ)
  exact ⟨e.large.trans hx,e.tile.trans hx,e.tags.trans hx,e.rows.trans hx,
    e.clip.trans hx,e.length.trans hx,e.positive,e.small,hz.trans e.fee,hz.trans e.all,
    hz.trans e.rare,e.cost.trans hw,e.budget.trans hw⟩

namespace Tower
variable (h : Tower ℓ g v x) (e : Prepared ℓ g x m M C a μ ν ε)
include h e

theorem fit (hk : 0 < k) : Fit (choosePlan g v x μ) ℓ m M C k := by
  have hx := h.realpos
  have hg := h.base.size
  have hu : 1 ≤ (x:ℝ)^(700*g) * μ := by
    have ht : (x:ℝ) ≤ (x:ℝ)^(700*g) := le_self_pow₀ h.one (by omega)
    exact (((div_le_iff₀ hx).mp e.fee).trans_eq (mul_comm μ (x:ℝ))).trans (mul_le_mul_of_nonneg_right ht e.positive.le)
  have hp : (capPins ℓ M m:ℝ) ≤ (x:ℝ)^(700*g)*μ := by
    have hs : (capPins ℓ M m:ℝ) ≤ (x:ℝ)^(630*g+6) := by exact_mod_cast h.pins_le e.tags e.rows
    calc
      _ ≤ ((x:ℝ)^(630*g+6) * x) * (1/(x:ℝ)) := hs.trans_eq (by field_simp)
      _ ≤ _ := mul_le_mul (by rw [← pow_succ]; exact pow_le_pow_right₀ h.one (by omega))
        e.fee (by positivity) (by positivity)
  have hs : (x:ℝ)^(700*g) * (1/(x:ℝ)^(10*expn g)) ≤ 1 :=
    h.thin.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ h.one))
  refine ⟨h.scope e.tags e.positive e.cost, ?_⟩
  constructor
  · norm_num
  · simp only [Plan.localFee,vicinity,choosePlan]; positivity
  · simp only [choosePlan]; positivity
  · exact hs
  · exact pow_pos hx _
  · exact hu
  · exact e.small
  · exact hp
  exact hk

theorem unit_le :
    unitCost ℓ m M (x^(1000*g)) μ * (x:ℝ)^(700*g) ≤ 1/(x:ℝ) := by
  have hp := e.positive
  have hx := h.realpos
  rw [unitCost,Nat.cast_pow,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hx,one_mul]
  calc
    _ ≤ ((x:ℝ)*μ^2)*x^(700*g)*x := by have := e.budget; gcongr
    _ = (x:ℝ)^(700*g+2)*μ^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by have := h.base.size; omega))
      (sq_nonneg μ)

theorem atom_le :
    (a:ℝ) * (1/(x:ℝ)^(10*expn g)) * (x:ℝ)^(700*g) ≤ 1/(x:ℝ) := by
  rw [mul_assoc,mul_comm (1/(x:ℝ)^(10*expn g))]
  have ht : (a:ℝ) ≤ (x:ℝ)^1 := by rw [pow_one]; exact Nat.cast_le.mpr e.length
  simpa only [pow_one] using small_mul h.one (Nat.cast_nonneg a) ht h.thin
    (show 1+1 ≤ 8*expn g by have := h.ten; omega)

end Tower

end Mott.Profile
