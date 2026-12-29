module

public import Sweep.VisitWeight

/-! # Removing the length weights without a separate assumption excluding mesoscopic dust -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {p n k l r : ℕ} {f g : Wiring p} {P : Finset (Fin p)}
  {x y a b z : Fin p} {i j h : Fin r} {X : Fin r → Fin p} {τ : Wiring r}


def outcome (X : Fin r → Fin p) (k : ℕ) (τ : Wiring r) (f : Wiring p) :=
  flag (Function.Injective X ∧ (∀ h, Long k f (X h)) ∧ Order X τ f)

def difference (X : Fin r → Fin p) (i j : Fin r) (k : ℕ) (τ : Wiring r) (f : Wiring p) :=
  outcome X k (τ * swap i j) f - outcome X k τ f

def payment (X : Fin r → Fin p) (i j : Fin r) (n : ℕ) (G : Wiring p → ℝ) (f : Wiring p) :=
  flag (Function.Injective X) * weight (roots X) (X i) (X j) n f * G f

theorem Apart.outcome_eq (ha : Apart X n f) (hk : k ≤ n) (i j : Fin r) (τ : Wiring r) :
    outcome X k τ f = pairLong k (X i) (X j) f * observe X i j k τ f := by
  have hh : (Function.Injective X ∧ (∀ h, Long k f (X h)) ∧ Order X τ f) ↔
      (Long k f (X i) ∧ Long k f (X j)) ∧ (Aside X i j k f ∧ Order X τ f) := by
    refine ⟨fun h => ⟨⟨h.2.1 i,h.2.1 j⟩,fun z _ _ => (ha.reach hk).mpr (h.2.1 z),h.2.2⟩,
      fun h => ⟨ha.inj,fun z => ?_,h.2.2⟩⟩
    by_cases hi : z = i
    · exact hi.symm ▸ h.1.1
    by_cases hj : z = j
    · exact hj.symm ▸ h.1.2
    exact (ha.reach hk).mp (h.2.1 z hi hj)
  rw [outcome,hh,pairLong,observe]
  by_cases h : Long k f (X i) ∧ Long k f (X j) <;> simp [flag,h]

theorem payment_bound (hn : 0 < n) (G : Wiring p → ℝ) (hg : |G f| ≤ 1) :
    |payment X i j n G f| ≤ 1 := by
  have hu := weight_unit hn f (roots X) (X i) (X j)
  rw [payment,abs_mul,abs_of_nonneg (mul_nonneg (flag_nonneg _) hu.1)]
  exact (mul_le_of_le_one_right (mul_nonneg (flag_nonneg _) hu.1) hg).trans
    ((mul_le_of_le_one_right (flag_nonneg _) hu.2).trans (flag_unit _).2)

theorem compare (hn : 0 < n) (hk : k ≤ n) (hij : i ≠ j) (X : Fin r → Fin p)
    (τ : Wiring r) (f : Wiring p) :
    |difference X i j k τ f - payment X i j n (exchangeScore X i j k τ) f| ≤
      bias k (X i) (X j) f - payment X i j n (splitScore (X i) (X j)) f +
        2*(k/(n:ℝ)) + 5*flag (¬ Apart X n f) := by
  by_cases ha : Apart X n f
  · rw [difference,ha.outcome_eq hk i j,ha.outcome_eq hk i j,payment,payment,
      flag_one ha.inj,one_mul,flag_zero (not_not.mpr ha),mul_zero,add_zero,← mul_sub]
    have hb := (order_test ha.inj hij k τ).bound f
    unfold exchangeScore at hb ⊢
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (ha.calibrate hn hij hk)
  rw [flag_one ha]
  have he : |difference X i j k τ f| ≤ 1 := by
    unfold difference outcome flag; split <;> split <;> norm_num
  have hv := payment_bound (X := X) (i := i) (j := j) (f := f) hn
    (exchangeScore X i j k τ) (by unfold exchangeScore observe flag; split <;> split <;> norm_num)
  have hs := payment_bound (X := X) (i := i) (j := j) (f := f) hn
    (splitScore (X i) (X j)) (by unfold splitScore flag; split <;> norm_num)
  have hb : -2 ≤ bias k (X i) (X j) f := by
    unfold bias pairLong flag; split <;> split <;> norm_num
  have hc : 0 ≤ (k:ℝ)/n := by positivity
  exact (abs_sub _ _).trans (by linarith only [hb,he,hv,(abs_le.mp hs).2,hc])

end Mott.Marks
