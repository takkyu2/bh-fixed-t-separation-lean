module

public import Sweep.TicketProbe
public import Mott.CycleVector
public import Mott.Retained

/-! # The full distribution on cycles and its squared mass -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

namespace Tip
variable {p : ℕ}

def chip (σ : Wiring p) (k : ℕ) (i : Fin p) (D : Finset (Fin p)) :=
  flag (Long k σ i) * cycleAt σ i D

def globalCoord (σ : Wiring p) (D : Finset (Fin p)) :=
  (∑ i, cycleAt σ i D) / p

def lengthFrac (σ : Wiring p) (i : Fin p) := ((orbit σ i).card:ℝ) / p
def gramMass (σ : Wiring p) := tag σ / p

theorem length_unit (σ : Wiring p) (i : Fin p) : lengthFrac σ i ∈ Set.Icc (0:ℝ) 1 := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt i.isLt)
  have hl : (orbit σ i).card ≤ p := (card_le_univ _).trans_eq (Fintype.card_fin p)
  exact ⟨by unfold lengthFrac; positivity,(div_le_one hp).mpr (Nat.cast_le.mpr hl)⟩

theorem mass_repr (σ : Wiring p) : gramMass σ = (∑ i, lengthFrac σ i) / p := by
  simp only [gramMass,tag,lengthFrac,sum_div]

theorem gram_unit [NeZero p] (σ : Wiring p) : gramMass σ ∈ Set.Icc (0:ℝ) 1 := by
  rw [mass_repr]
  refine ⟨div_nonneg (sum_nonneg fun i _ => (length_unit σ i).1) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr (NeZero.pos p))).mpr ?_⟩
  exact (sum_le_sum (fun i _ => (length_unit σ i).2)).trans_eq (by simp)

theorem chip_gram (σ : Wiring p) (k : ℕ) (i j : Fin p) :
    (∑ D, chip σ k i D * chip σ k j D) =
      flag (Long k σ i ∧ σ.SameCycle i j) := by
  simp only [chip,mul_mul_mul_comm (flag (Long k σ i)) _ (flag (Long k σ j)),← mul_sum,
    cycleAt_same]
  by_cases h : σ.SameCycle i j
  · by_cases hl : Long k σ j <;> simp [flag,long_same h,h,hl]
  simp [flag,h]

theorem global_at (σ : Wiring p) (i : Fin p) :
    (∑ D, cycleAt σ i D * globalCoord σ D) = lengthFrac σ i := by
  simp only [globalCoord,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]
  simp_rw [cycleAt_same,Atlas.flag_count]
  rfl

theorem global_gram (σ : Wiring p) : (∑ D, globalCoord σ D ^ 2) = gramMass σ := by
  simp_rw [sq,mass_repr,← global_at σ]
  rw [sum_comm (s := (univ : Finset (Fin p))),sum_div]
  refine sum_congr rfl fun D _ => ?_
  rw [← sum_mul,← div_mul_eq_mul_div]
  rfl

theorem chip_dot (σ : Wiring p) (k : ℕ) (i : Fin p) :
    (∑ D, chip σ k i D * globalCoord σ D) = flag (Long k σ i) * lengthFrac σ i := by
  simp only [chip,mul_assoc,← mul_sum,global_at]

end Tip
end Mott
