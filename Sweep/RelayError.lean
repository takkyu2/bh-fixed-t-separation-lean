module

public import Sweep.RelayCap

/-! # Mean square error of using the unmarked approximation at one spatial site -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain
variable {X Y : Type} {R : X → Y → Prop} {x z : X} {y w : Y}
  {A B : Finset X} {A' B' : Finset Y} {n m k : ℕ}

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
  {D : Switches ι X} {E : Switches κ Y} {c : Toss ι} {d : Toss κ}
  {p : X → ℕ} {q : Y → ℕ}

variable [Fintype X] [Fintype Y]

variable {P : Finset X} {P' : Finset Y} {l : ℕ}

variable {L M : ℕ} {s : X → Site L} {t : Y → Site M}
  {u o : Site L} {v a : Site M} {g : Axis → X → ℝ} {j : Axis → Y → ℝ}

open Spray
variable [Fintype ι] [NeZero L] {Q N H F : ℕ} {r : ℝ}


def relayError (D : Switches ι X) (r : ℝ) (s : X → Site L) (Q m F N H k : ℕ) :=
  (2 * fieldCap Q k)^2 * (Resolvent.room Q (k+m+1) * cutRisk D r s Q m F N H)

theorem LocalTerm.mse (hd : D.Built) (hf : Embedded D s g) (hs : Crowded s Q)
    (hm : m ≤ H^2) (ht : 1 ≤ H) (hn : window Q L ≤ 2^N) (hl : Patch.width (H^2) ≤ L)
    (hp : 0 < r) (hu : r ≤ 1/2) (hk : Patch.width (k+m+1) ≤ L) (F : ℕ)
    (b : LocalTerm) (i : Axis) (o u : Site L) :
    (blend ι (uniformPins X hp hu)).eval (fun z =>
      (b.field D s g m k r z.1 (marks z.2) i o u -
        b.approx D s g m k (Resolvent.room Q (H^2)) r z.1 i o u)^2) ≤ relayError D r s Q m F N H k := by
  have hh := window_paid D hd hf hs hm ht hn hl hp hu hk u F
  rw [Weighted.event_flag] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (sq_nonneg (2 * fieldCap Q k)))
  rw [← Weighted.eval_mul]
  refine Weighted.eval_mono _ fun z _ => ?_
  by_cases he : matchWindow s u (k+m+1) (kept D z) (lasting (D.run z.1) (Resolvent.room Q (H^2)))
  · rw [flag_zero (not_not.mpr he),mul_zero,match_approx hd hf he,sub_self]
    norm_num
  rw [flag_one he,mul_one,← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
  rw [two_mul]
  exact add_le_add (b.size hd hf hs hp hu z.1 _ _ _ _ _ _) (b.size hd hf hs hp hu z.1 _ _ _ _ _ _)

end Mott.Spatial
