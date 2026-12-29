module

public import Sweep.CubeCost
public import Sweep.MarkHigh

/-! # Collecting a neutral local reading into spatial difference coefficients -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] {x y k : Site L} {R : ℝ}
open Tags
variable {n : ℕ} {F : Site L → Site L → ℝ} {A : (Site L → ℝ) → ℝ}

open Sweep.Chain
variable {X : Type} [Fintype X] {s : X → Site L} {q : X → ℝ} {Q : ℕ}

def probe (x y : Site L) := flag (y = x)

def rootField (s : X → Site L) (H : X → Site L → ℝ) (o x : Site L) :=
  ∑ z ∈ univ with s z = x, H z (x+o)

def action (s : X → Site L) (q : X → ℝ) (f : Site L → ℝ) := ∑ z, q z * f (s z)

theorem root_tests (s : X → Site L) (H : X → Site L → ℝ) (n : ℕ) (f : Site L → ℝ) :
    tests n (rootField s H) f =
      ∑ z, ∑ o ∈ ball 0 n, H z (s z + o) * (f (s z + o) - f (s z)) := by
  unfold tests
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  conv_rhs => rw [← sum_fiberwise (s := univ) s]
  refine sum_congr rfl fun x _ => ?_
  rw [rootField,sum_mul]
  exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

theorem probe_sum (hx : separation x y ≤ n) (f : Site L → ℝ) :
    ∑ o ∈ ball (0:Site L) n, (f (x+o) - f x) * probe (x+o) y = f y - f x := by
  have hb : y-x ∈ ball (0 : Site L) n := by
    have he := translate_sep 0 (y-x) x
    rw [add_zero,add_sub_cancel] at he
    exact mem_ball.mpr (he.symm.le.trans hx)
  rw [sum_eq_single_of_mem _ hb,add_sub_cancel,probe,flag_one rfl,mul_one]
  intro o _ ho
  rw [probe,flag_zero (show y ≠ x+o by rintro rfl; simp at ho),mul_zero]

omit [NeZero L] in
theorem root_size (hs : Crowded s Q) {H : X → Site L → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hh : ∀ z y, |H z y| ≤ a) (o x : Site L) :
    |rootField s H o x| ≤ Q * a := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ a
    (fun z _ => hh z _)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by
    rw [← Mott.Wind.Resolvent.count_site]; exact hs x)) ha

end Mott.Spatial
