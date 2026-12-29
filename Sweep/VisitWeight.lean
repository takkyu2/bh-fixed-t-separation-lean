module

public import Sweep.VisitLength

/-! # Pair calibration by the known same-cycle second moment -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {p n k l r : ℕ} {f g : Wiring p} {P : Finset (Fin p)}
  {x y a b z : Fin p} {i j h : Fin r} {X : Fin r → Fin p} {τ : Wiring r}


def ratio (P : Finset (Fin p)) (x : Fin p) (n : ℕ) (f : Wiring p) :=
  ((start f P n x).card : ℝ) / n

def weight (P : Finset (Fin p)) (x y : Fin p) (n : ℕ) (f : Wiring p) :=
  ratio P x n f * ratio P y n f

theorem ratio_unit (hn : 0 < n) (f : Wiring p) (P : Finset (Fin p)) (x : Fin p) :
    ratio P x n f ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold ratio; positivity, by
    rw [ratio,div_le_iff₀ (by positivity : (0:ℝ) < n),one_mul]
    exact Nat.cast_le.mpr (start_bound _ _ _ _)⟩

theorem weight_unit (hn : 0 < n) (f : Wiring p) (P : Finset (Fin p)) (x y : Fin p) :
    weight P x y n f ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (ratio_unit hn _ _ _).1 (ratio_unit hn _ _ _).1,
    (mul_le_of_le_one_right (ratio_unit hn _ _ _).1
      (ratio_unit hn _ _ _).2).trans (ratio_unit hn _ _ _).2⟩

theorem ratio_small (hx : x ∈ P) (hl : ¬ Long k f x) :
    ratio P x n f ≤ k/(n:ℝ) :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr ((card_le_card (start_orbit hx)).trans
    (le_of_not_gt hl))) (Nat.cast_nonneg _)

def pairLong (k : ℕ) (x y : Fin p) (f : Wiring p) := flag (Long k f x ∧ Long k f y)

theorem weight_excess (hn : 0 < n) (hx : x ∈ P) (hy : y ∈ P) (k : ℕ) (f : Wiring p) :
    weight P x y n f ≤ pairLong k x y f + k/(n:ℝ) := by
  by_cases hl : Long k f x ∧ Long k f y
  · rw [pairLong,flag_one hl]
    exact (weight_unit hn f P x y).2.trans (le_add_of_nonneg_right (by positivity))
  rw [pairLong,flag_zero hl,zero_add,weight]
  by_cases hr : Long k f x
  · exact (mul_le_of_le_one_left (ratio_unit hn f P y).1 (ratio_unit hn f P x).2).trans
      (ratio_small hy (fun h => hl ⟨hr,h⟩))
  exact (mul_le_of_le_one_right (ratio_unit hn f P x).1 (ratio_unit hn f P y).2).trans
    (ratio_small hx hr)

theorem Apart.saturated (ha : Apart X n f) (hn : 0 < n) (hij : i ≠ j)
    (hs : f.SameCycle (X i) (X j)) : weight (roots X) (X i) (X j) n f = 1 := by
  rw [weight,ratio,ratio,
    full_start (root_mem X i) ((ha.reach le_rfl).mpr (ha.same_long hij hs)),
    full_start (root_mem X j) ((ha.reach le_rfl).mpr (ha.same_long hij.symm hs.symm)),
    div_self (by positivity : (n:ℝ) ≠ 0),mul_one]

def bias (k : ℕ) (x y : Fin p) (f : Wiring p) := pairLong k x y f - 2 * flag (f.SameCycle x y)

theorem Apart.calibrate (ha : Apart X n f) (hn : 0 < n) (hij : i ≠ j) (hk : k ≤ n) :
    |pairLong k (X i) (X j) f - weight (roots X) (X i) (X j) n f| ≤
      bias k (X i) (X j) f - weight (roots X) (X i) (X j) n f * splitScore (X i) (X j) f +
        2*(k/(n:ℝ)) := by
  rw [bias,splitScore]
  by_cases hs : f.SameCycle (X i) (X j)
  · rw [flag_one hs,ha.saturated hn hij hs,pairLong,flag_one
      (And.intro (long_mono (ha.same_long hij hs) hk) (long_mono (ha.same_long hij.symm hs.symm) hk)),
      sub_self,abs_zero]
    linarith only [show 0 ≤ (k:ℝ)/n by positivity]
  rw [flag_zero hs,abs_le]
  constructor <;> linarith only [weight_excess hn (root_mem X i) (root_mem X j) k f,
    show 0 ≤ (k:ℝ)/n by positivity]

end Mott.Marks
