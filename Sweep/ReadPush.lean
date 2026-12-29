module

public import Sweep.ReadPulse

/-! # Restriction of observations after averaging the independent site seeds -/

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

variable (e : Site L ↪ Site M) [NeZero L]
 [NeZero M] {hm : width R ≤ M} {v : Site M}
  {f : Survey R K n m → ℝ}

def meanOn (hl : width R ≤ L) (hk : 2 ≤ K) (cal : Calendar τ m d)
    (f : Survey R K n m → ℝ) (u : Site L) (A : FilmBag L K n m) :=
  (unif (Noise L K n m)).eval fun ξ => observe hl hk cal f u (A,ξ)

omit [NeZero M] in
theorem meanOn_map (he : ∀ a, e (pointAt hl u a) = pointAt hm v a)
    (hk : 2 ≤ K) (cal : Calendar τ m d) (f : Survey R K n m → ℝ) (A : FilmBag L K n m) :
    meanOn hm hk cal f v (A.map (embed e K n m)) = meanOn hl hk cal f u A := by
  unfold meanOn
  rw [← noise_restrict (G := Dice K n m) e.injective]
  apply congrArg (unif (Noise M K n m)).eval
  funext ξ
  apply congrArg f
  apply Survey.ext
  · funext z a k b
    simp only [survey,← he,seated_map]
  · funext z a b
    simp only [survey,← he,gate_map]
  funext a
  simp only [survey,← he,Function.comp_apply]

end Mott.Spatial
