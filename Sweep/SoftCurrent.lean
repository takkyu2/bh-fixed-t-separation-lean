module

public import Sweep.SoftScale
public import Sweep.PinResidual

/-! # Total current carried by all omitted cycles and the signed energy identity -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


open Spray

variable (S : Spray α)

theorem dark_flow (f : Perm α) (P : Finset α) (q : α → ℝ) :
    ∑ C ∈ dark f P, flow q C = flow q univ - flow q (mesh f P) := by
  let T := univ \ mesh f P
  have ht (x : α) (hx : x ∈ T) : loop f x ∈ dark f P :=
    mem_filter.mpr ⟨listed f x,(no_pin _ _ _).mpr (mt mem_mesh.mpr (mem_sdiff.mp hx).2)⟩
  have he (C : Finset α) (hc : C ∈ dark f P) :
      T.filter (fun x => loop f x = C) = C := by
    ext x
    rw [mem_filter]
    constructor
    · rintro ⟨_,rfl⟩
      exact own _ _
    exact fun hx => ⟨mem_sdiff.mpr ⟨mem_univ _,fun h => disjoint_left.mp
      (dark_off hc) h hx⟩,identify (mem_filter.mp hc).1 hx⟩
  unfold flow
  rw [← sum_sdiff_eq_sub (subset_univ (mesh f P)),← sum_fiberwise_of_maps_to ht q]
  exact sum_congr rfl fun C hc => by rw [he C hc]

theorem dark_cross (f : Perm α) (P : Finset α) (q : α → ℝ) :
    ∑ C ∈ dark f P, flow q (mesh f P ∪ C) * flow q C =
      flow q (mesh f P) * (flow q univ - flow q (mesh f P)) + removedPower f P q := by
  rw [← dark_flow,removedPower,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun C hc => ?_
  unfold flow cost
  rw [sum_union (dark_off hc)]
  ring

def remainder (a₀ : Finset α → ℝ) (q : α → ℝ) (B : Finset α) :=
  flow q univ - kernelTrace D S B q + a₀ B * flow q B

theorem current_square (hs : Covers D S) (a₀ : Finset α → ℝ) (q : α → ℝ) :
    ((blend ι S).eval fun a =>
      let B := kept D a
      let M := flow q B
      arcPower (D.run a.1) (marks a.2) q + (1+2*a₀ B) * M^2 +
        (remainder D S a₀ q B - M)^2) =
    ((blend ι S).eval fun a =>
      kernelEnergy D S (kept D a) q + (remainder D S a₀ q (kept D a))^2) := by
  have h₁ := all_first D S hs (flow q) (fun _ => q)
  change _ = (blend ι S).eval (fun a => ∑ C ∈ dark (D.run a.1) (marks a.2),
    flow q (kept D a ∪ C) * flow q C) at h₁
  have h₂ := renewal_eq D S hs q
  unfold renewal at h₂
  have h (a : Toss ι × Toss α) :
      let B := kept D a
      let M := flow q B
      (1+2*a₀ B) * M^2 + (remainder D S a₀ q B - M)^2 =
        2 * (M * kernelTrace D S B q) - 2 * (M * (flow q univ - M)) +
        (remainder D S a₀ q B)^2 := by
    unfold remainder
    ring
  simp only [kept,dark_cross,Weighted.eval_add] at h₁
  simp only [add_assoc,h]
  simp only [kept,Weighted.eval_add,Weighted.eval_mul,Weighted.eval_sub] at h₂ ⊢
  linarith only [h₁,h₂]

end Mott.Wind.Resolvent
