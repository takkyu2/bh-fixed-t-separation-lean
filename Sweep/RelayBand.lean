module

public import Sweep.RelayError

/-! # A uniform spectral estimate with all dependence on marks removed -/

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


def LocalTerm.meanBand (D : Switches ι X) (s : X → Site L) (g : Axis → X → ℝ)
    (m k l : ℕ) (r R : ℝ) (b : LocalTerm) (i : Axis) (o : Site L) :=
  (fair ι).law.eval fun c => bandPower R (b.approx D s g m k l r c i o)

theorem LocalTerm.band (hd : D.Built) (hf : Embedded D s g) (hs : Crowded s Q)
    (hm : m ≤ H^2) (ht : 1 ≤ H) (hn : window Q L ≤ 2^N) (hl : Patch.width (H^2) ≤ L)
    (hp : 0 < r) (hu : r ≤ 1/2) (hk : Patch.width (k+m+1) ≤ L) (F : ℕ)
    (b : LocalTerm) (i : Axis) (o : Site L) (R : ℝ) :
    (blend ι (uniformPins X hp hu)).eval (fun z =>
      bandPower R (b.field D s g m k r z.1 (marks z.2) i o)) ≤
    2 * b.meanBand D s g m k (Resolvent.room Q (H^2)) r R i o +
      2 * ((L^3:ℕ):ℝ) * relayError D r s Q m F N H k := by
  let T := uniformPins X hp hu
  have hh := (blend ι T).eval_mono fun z _ =>
    band_difference R (b.field D s g m k r z.1 (marks z.2) i o)
      (b.approx D s g m k (Resolvent.room Q (H^2)) r z.1 i o)
  rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul,Weighted.eval_sum] at hh
  refine hh.trans (add_le_add (le_of_eq ?_) ?_)
  · rw [Resolvent.blend,Weighted.paired_eval]
    simp only [Weighted.eval_const,T.total,mul_one,meanBand]
  have hb := sum_le_card_nsmul univ (fun u => (blend ι T).eval fun z =>
    (b.field D s g m k r z.1 (marks z.2) i o u -
      b.approx D s g m k (Resolvent.room Q (H^2)) r z.1 i o u)^2) (relayError D r s Q m F N H k)
      (fun u _ => b.mse hd hf hs hm ht hn hl hp hu hk F i o u)
  rw [card_univ,site_card,nsmul_eq_mul] at hb
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb zero_le_two

end Mott.Spatial
