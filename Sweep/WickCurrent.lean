module

public import Sweep.GroveTrial

/-! # The displacement carried on the large component -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 250000000000

variable {d₀ b j h C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}


def current (i : Axis) (x : Root τ L K n m d) :=
  if P.regular x.2 then
    stream x.2.book.floorSite (x.2.book.floorStep i) (P.bulk x.2) x.1
  else 0

theorem current_size (i : Axis) (x : Root τ L K n m d) : |P.current i x| ≤ P.load x := by
  rw [current,load]
  split
  · exact stream_size (q:=x.2.book.floorStep i) x.2.book.floorSite
      (fun z => disp_bound x.2.book i z) (P.bulk x.2) x.1
  simp

theorem current_four (ha : P.access C n) (h : Wide a C m w 600000 j) (i : Axis) :
    (P.root n).eval (fun x => (P.current i x)^4) ≤ Weighted.tailCap j 4 10 := by
  refine ((P.root n).eval_mono ?_).trans (P.load_moment ha 4 h)
  intro x _
  rw [show 4 = 2*2 by decide,pow_mul,← sq_abs (P.current i x),← pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (P.current_size i x) _

theorem load_cap (x : Root τ L K n m d) : P.load x ≤ marks L := by
  rw [load]
  split
  · rename_i he
    exact (P.count x he).trans (Nat.cast_le.mp P.hi.mass.bound)
  exact Nat.zero_le _

theorem current_error (i : Axis) (x : Root τ L K n m d) :
    (P.current i x - P.field i x)^2 ≤ (4*(marks L:ℝ)^2) * flag (P.debris x) := by
  by_cases he : P.debris x
  · rw [flag_one he,mul_one,← sq_abs]
    have hh : (P.load x:ℝ) ≤ marks L := Nat.cast_le.mpr (P.load_cap x)
    exact (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add ((P.current_size i x).trans hh)
        ((P.field_size i x).trans hh))) 2).trans_eq (by ring)
  have hh : P.current i x = P.field i x := by
    rw [current,field]
    split
    · exact stream_same _ _ x.1 fun z hz => ⟨fun ha => P.bulk_subset _ ha,fun ha =>
        by by_contra hn; exact he ⟨z,hz,ha,hn⟩⟩
    rfl
  simp [hh,flag_zero he]

theorem current_paid (hp : P.paid n) (i : Axis) :
    (P.root n).eval (fun x => (P.current i x - P.field i x)^2) ≤
      8*(marks L:ℝ)^5/(L:ℝ)^3 := by
  refine ((P.root n).eval_mono (fun x _ => P.current_error i x)).trans ?_
  rw [Weighted.eval_mul,← Weighted.event_flag]
  exact (mul_le_mul_of_nonneg_left (P.debris_price hp) (by positivity)).trans_eq (by ring)

end Mott.Scene.Trial
