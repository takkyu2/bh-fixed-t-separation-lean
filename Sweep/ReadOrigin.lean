module

public import Sweep.ReadShift

/-! # Stationarity of every observation at fixed and at fluctuating particle number -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags
variable {τ : Type} {L M P K n m p d κ R : ℕ} [NeZero K] {cal : Calendar τ m d}
  {A A' : FilmBag L K n m} {t : Stamp n m} {x y : Site L} {k : ℕ}

open Book
variable {ξ ξ' : Noise L K n m} {hk : 2 ≤ K} {hl : width R ≤ L} {u : Site L}

variable [NeZero L] {r t h : ℝ} {f : Survey R K n m → ℝ}
  (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
open Catalogue

theorem grand_origin (hl : width R ≤ L) (hk : 2 ≤ K) (cal : Calendar τ m d)
    (f : Survey R K n m → ℝ) (h : ℝ) (u : Site L) :
    ((grand H h).paired (unif (Noise L K n m))).eval (observe hl hk cal f u) =
      ((grand H h).paired (unif (Noise L K n m))).eval (observe hl hk cal f 0) := by
  simp only [Weighted.paired_eval,grand,grand_eval,localMean]
  exact congrArg (· / _) (translate_mass (by unfold width at hl; omega)
    u r h t (meanOn_add hl hk cal f u))

theorem filled_origin (hl : width R ≤ L) (hk : 2 ≤ K) (cal : Calendar τ m d)
    (f : Survey R K n m → ℝ) (h : ℝ) (u : Site L) :
    ((filled H h).paired (unif (Noise L K n m))).eval (observe hl hk cal f u) =
      ((filled H h).paired (unif (Noise L K n m))).eval (observe hl hk cal f 0) := by
  simp only [Weighted.paired_eval,filled,zero_eval,marked]
  refine congrArg (· / _) (translate_mass (by unfold width at hl; omega)
    u r h t (f := fun P => flag (Catalogue.charge excess P = 0) * meanOn hl hk cal f 0 P)
    (g := fun P => flag (Catalogue.charge excess P = 0) * meanOn hl hk cal f u P) ?_)
  intro P
  rw [meanOn_add,Catalogue.charge,sum_map,Catalogue.charge]
  simp only [embed_apply,excess_fill]

end Mott.Spatial
