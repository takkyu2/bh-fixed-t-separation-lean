module

public import Sweep.TagBall

/-! # Exact transport of the confined canonical probe to one reference cube -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch
variable {R L k n m d K : ℕ} [NeZero L] {r t h w β : ℝ}
    {x : Site L} {a b : Config (Site (width R)) k}

theorem narrow_map (hl : width R ≤ L) (hd : d ≤ R) (x : Site L)
    {u : Site (width R) → ℕ} {v : Site L → ℕ} (hu : ∀ y, v (locate (centred hl x) y) = u y)
    (k : ℕ) (r t : ℝ) :
    ByMap (liftTags (locate (centred hl x)) k) (narrow k (Patch.origin R) d r t u)
      (narrow k x d r t v) := by
  constructor
  · intro a b
    simp only [narrow,trim_eq,inside_map]
    split
    next h =>
      rw [tag,tag,of_apply,of_apply,price_map _ hu]
      congr 1
      simp only [parallelStep,of_apply,lift_at]
      refine prod_congr rfl fun i _ => ?_
      rw [(same_cube (centred hl x) r).rates _ (ball_core hd h.1 i) _ (ball_core hd h.2 i)]
      simp
    rfl
  intro a ha b
  rw [narrow,trim_eq,ite_eq_right (fun h => ha (inside_image hl hd h.1))]

variable [NeZero K]

theorem sample_map (hl : width R ≤ L) (hd : d ≤ R) (x : Site L)
    (A : Finset (Film (Site (width R)) K n m)) (k : ℕ) (r t : ℝ) :
    sample x d k r t (A.map (embed (locate (centred hl x)) K n m)) =
    sample (Patch.origin R) d k r t A := by
  let e := locate (centred hl x)
  have hh := ByMap.run (fun j : Fin (m+1) => ByMap.run fun i : Fin (n+1) =>
    narrow_map hl hd x (loads_map e A j i) (k+1) r t)
  unfold sample
  have he := diagonal_map e hh (Patch.origin R)
  rw [show e (Patch.origin R) = x from centred_origin _ _] at he
  rw [he]

def cubeMean (K n m R d k : ℕ) [NeZero K] (r t h : ℝ) :=
  (catalog (cubicGraph (width R)) K n m).localMean (closedW (cubicRates _ r) h t)
    (sheet m (core (width R))) (sample (Patch.origin R) d k r t)

theorem on_cube (hl : width R ≤ L) (hd : d ≤ R) (x : Site L) (k : ℕ) (r t h : ℝ) :
    (catalog (cubicGraph L) K n m).localMean (closedW (cubicRates _ r) h t)
      ((sheet m (core (width R))).map (cell (locate (centred hl x)) m)) (sample x d k r t) =
      cubeMean K n m R d k r t h :=
  (same_cube (centred hl x) r).evaluate _ _ fun A _ => sample_map hl hd x A k r t

end Mott.Tags

