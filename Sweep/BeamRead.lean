module

public import Sweep.BeamCover
public import Sweep.RationLoss

/-! # Reading the local work discrepancy from the clipped comparison -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Chain Scene Scene.Trial Weighted
open scoped Fin.NatCast
variable {L b k j l R : ℕ} [NeZero L] [NeZero b]
  {T c d e z : ℝ} {u v : Site L} {Ω : Type} {P : Weighted Ω}

variable {A : Ω → Canvas L} {I : Axis → ℕ → Ω → Site L → ℝ}

variable {h : ℕ} {δ ε : ℝ} {r : Site L → ℕ}


namespace Canvas
variable (D : Canvas L)

def part (i : Axis) (v : Site L) (c : ℝ) :=
  ∑ y ∈ D.groupAt v, D.q i y * (D.V y - c)

def response (i : Axis) (b : ℕ) (u : Site L) :=
  (unif (Trio b)).eval fun l => D.part i (u+hop L l) (D.F u)

def localLine (i : Axis) (b : ℕ) (u : Site L) :=
  (unif (Trio b)).eval fun l => D.line i (u+hop L l)

theorem centered (i : Axis) (b : ℕ) (u : Site L) (z : ℝ) :
    D.response i b u - D.localLine i b u * (z-D.F u) =
      (unif (Trio b)).eval (fun l => D.part i (u+hop L l) z) := by
  rw [response,localLine,← eval_right,← eval_sub]
  refine eval_congr _ fun l _ => ?_
  simp only [part,groupAt,line,collectAt,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by ring

omit [NeZero b] in
theorem part_small (ha : D.sound) (hr : routes D.K D.s r)
    (hd : 0 ≤ δ) (hh : D.clean r u b h δ T)
    {x : D.X} (hx : nearest D.s (D.o+u) x) (i : Axis)
    (hv : separation v u ≤ 9*b) : |D.part i v (D.V x)| ≤ h * travel b h δ := by
  have hw := (sep_symm _ _).trans_le hv
  have he : #(D.groupAt v) ≤ h := (Nat.le_add_left _ _).trans (hh.1 _ hw)
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (g:=fun _ => travel b h δ) ?_).trans ?_)
  · intro y hy
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (ha.2.2 i y)).trans
      (D.walk_slot ha hr hd hh hx ?_)
    rw [(mem_filter.mp hy).2,distance_plus]
    exact hw
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (by unfold travel; positivity)

theorem response_small (ha : D.sound) (hr : routes D.K D.s r)
    (hd : 0 ≤ δ) (hh : D.clean r u b h δ T)
    {x : D.X} (hx : nearest D.s (D.o+u) x) (i : Axis) (hb : b ≤ L) :
    |D.response i b u| ≤ h * travel b h δ + |D.localLine i b u| * |D.V x - D.F u| := by
  rw [← abs_mul]
  have he := abs_sub_le (D.response i b u) (D.localLine i b u * (D.V x-D.F u)) 0
  rw [sub_zero,sub_zero,centered] at he
  exact he.trans (add_le_add ((unif (Trio b)).abs_upper (unif_total _)
    fun l _ => D.part_small ha hr hd hh hx i (hop_move hb l u)) le_rfl)

end Canvas

end Mott.Spatial
