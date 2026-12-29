module

public import Sweep.CoilDefect

/-! # A subadditive excess of the covered displacement over a prescribed tolerance -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self ringSep ringSep_triangle)
variable {R D t l r : ℕ} {i : Axis} {q : X → ℝ} {v₀ : Site L → ℝ}

variable [DecidableEq X]

variable {q₃ : Axis → X → ℝ} {S : Finset ℕ} {z : ℕ} {d : ℝ} {M : Matrix X X ℝ}

variable {h H N k : ℕ} {F G W : X → X → ℝ → ℝ} {a e : ℝ}

def excessStep (r a : ℝ) := max (|a|-r) 0

def spill (K : Matrix X X ℝ) (q : X → ℝ) (h k : ℕ) (e : ℝ) :=
  sectorSum K q h k fun _ _ a => excessStep e a

theorem spill_mono (hk : Markov K) (q : X → ℝ) (h k : ℕ) (ha : a ≤ e) :
    spill K q h k e ≤ spill K q h k a :=
  sector_mono hk q h k fun _ _ _ => max_le_max (sub_le_sub_left ha _) le_rfl

theorem spill_add (hk : Markov K) (q : X → ℝ) (h m k : ℕ) (a e : ℝ) :
    spill K q (h+m) k (a+e) ≤ spill K q h (m+k) a + spill K q m (k+h) e := by
  refine sector_split hk _ _ _ _ fun _ _ _ u v => ?_
  unfold excessStep
  refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  exact (show |u+v|-(a+e) ≤ |u|-a+(|v|-e) by linarith only [abs_add_le u v]).trans
    (add_le_add (le_max_left _ _) (le_max_left _ _))

theorem spill_le (hk : Markov K) (s : X → Site L) (q : X → ℝ) (i : Axis) (R h k : ℕ) :
    spill K q h k R ≤ mismatch K s q i h k + 3*L*excursions K s R h k := by
  rw [← sector_remote K q,← sector_scale,mismatch,← sector_add]
  refine sector_mono hk _ _ _ fun x y v => ?_
  refine max_le ?_ (add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (remote_pos _ _ _ _)))
  have hh := abs_add_le (v - rise s i x y) (rise s i x y)
  rw [sub_add_cancel] at hh
  unfold remote
  split
  · linarith only [hh,rise_max s i x y,Nat.cast_nonneg (α := ℝ) R]
  next he =>
    have hu : |rise s i x y| ≤ R :=
      (height_dist s i x x y).trans (Nat.cast_le.mpr (le_of_not_gt he))
    linarith only [hh,hu]

omit [NeZero L] in
theorem spill_closed {p : X → ℝ} (hk : Markov K) (hf : Lift K q p L)
    (he : 2*e ≤ L) (n : ℕ) : (n+1:ℝ) * |rooted K q n| ≤ 2 * spill K q (n+1) 0 e := by
  have hh : (n+1:ℝ)*rooted K q n = ∑ x, walk K q (n+1) x x (fun a => a) := by
    rw [first_identity,rooted]; ring
  rw [← abs_of_nonneg (show 0 ≤ (n+1:ℝ) by positivity),← abs_mul,hh,
    spill,sector_end,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← walk_smul]
  refine (walk_abs hk _ _ _ _ _).trans (hf.mono hk fun a ha => ?_)
  rcases ha.turn with h|h
  · rw [h,abs_zero]; exact mul_nonneg zero_le_two (le_max_right _ _)
  unfold excessStep
  linarith only [he,h,le_max_left (|a|-e) (0:ℝ)]

end Sweep.Chain
