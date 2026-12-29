module

public import Sweep.TagSample
public import Sweep.PatchRadius

/-! # A local bag function supported on a uniformly bounded spacetime cylinder -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

variable {L k n m d K : ℕ} {r t h w β : ℝ}
    {x : Site L} {a b : Config (Site L) k}

open Patch

theorem run_eq {I A : Type} [Fintype I] [DecidableEq I] (T : A → Matrix I I ℝ)
    {p q : Fin (n+1) → A} (h : ∀ i, T (p i) = T (q i)) : run T p = run T q :=
  congrArg (fun f => (List.ofFn f).prod) (funext h)

theorem narrow_eq {u v : Site L → ℕ} (h : ∀ y ∈ ball x d, u y = v y)
    (k : ℕ) (r t : ℝ) : narrow k x d r t u = narrow k x d r t v := by
  ext a b
  rw [narrow,narrow,trim_eq,trim_eq]
  split
  next ha =>
    have hc : price u a = price v a := by
      rw [charge_at,charge_at]
      exact congrArg _ (sum_congr rfl fun i _ => congrArg Nat.cast (h _ (mem_ball.mpr (ha.1 i))))
    rw [tag,tag,of_apply,of_apply,hc]
  rfl

theorem sample_local [NeZero K] (hr : 0 ≤ r) (ht : 0 ≤ t) (x : Site L) (d k : ℕ) :
    (catalog (cubicGraph L) K n m).Local (sheet m (ball x d)) (sample x d k r t) := by
  refine ⟨fun A => (sample_estimate hr ht x d k A).1,fun A C he => ?_⟩
  have hh : run (run (narrow (k+1) x d r t)) (loads A) =
      run (run (narrow (k+1) x d r t)) (loads C) := by
    refine run_eq _ fun j => run_eq _ fun i => narrow_eq (fun y hy => ?_) _ _ _
    exact loads_congr (fun p hp => he p ⟨(j,y),mem_product.mpr ⟨mem_univ _,hy⟩,hp⟩) _
  rw [sample,sample,hh]

theorem ball_count [NeZero L] (hl : width d ≤ L) (x : Site L) (m : ℕ) :
    (sheet m (ball x d)).card ≤ (m+1) * (width d)^3 := by
  rw [sheet,card_product,card_univ,Fintype.card_fin]
  apply Nat.mul_le_mul_left
  have hsub : ball x d ⊆ (core (width d)).map (locate (centred hl x)) := by
    rw [locate_window]
    exact fun _ hy => centred_cover hl (mem_ball.mp hy)
  refine (card_le_card hsub).trans ?_
  rw [card_map,← site_card]
  exact card_le_univ _

end Mott.Tags

