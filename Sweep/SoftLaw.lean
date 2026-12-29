module

public import Sweep.SoftField

/-! # The renewal law on a retained switch circuit with deterministic attenuation -/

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

theorem incoming_pair (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hl : D.left i ∈ B) (hr : D.right i ∈ B) (q : α → ℝ) :
    let w := (biasIn D S B q (D.left i) + q (D.left i) +
      (biasIn D S B q (D.right i) + q (D.right i))) / 2
    incoming D S B q (D.run c (D.left i)) = w ∧ incoming D S B q (D.run c (D.right i)) = w := by
  obtain ⟨x,y,hg⟩ := hb.pair i
  have ht := leaving_pair D S hg hl hr q
  rw [leaving_eq D S (portion_pos D S hs hc) q hl,leaving_eq D S (portion_pos D S hs hc) q hr] at ht
  dsimp only
  rw [hg.left,hg.right]
  split
  · exact ht.symm
  exact ht

theorem incoming_unique (hs : Covers D S) (hc : mesh (D.run c) P = B) (q : α → ℝ)
    (hz : z ∈ B) (hd : ∀ a, D.run a z ∈ B → D.run a z = D.run c z) :
    incoming D S B q (D.run c z) = biasIn D S B q z + q z := by
  rw [← leaving_eq D S (portion_pos D S hs hc) q hz]
  refine congrArg (· / portion D S B) ((blend ι S).eval_congr fun a _ => ?_)
  rw [show out (D.run a.1) B (marks a.2) q z = entry (D.run a.1) B (marks a.2) q (D.run a.1 z) by simp [entry]]
  by_cases ha : D.run a.1 z ∈ B
  · rw [hd a.1 ha]
  simp only [entry,out_closed hz ha]

theorem incoming_single (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) (hz : z ∈ B)
    (ht : ∀ i, z = D.left i ∨ z = D.right i → ¬(D.left i ∈ B ∧ D.right i ∈ B)) :
    incoming D S B q (D.run c z) = biasIn D S B q z + q z := by
  refine incoming_unique D S hs hc q hz fun a ha => ?_
  by_cases hv : ∃ i, z = D.left i ∨ z = D.right i
  · obtain ⟨i,h⟩ := hv
    obtain ⟨x,y,hg⟩ := hb.pair i
    have hn := ht i h
    rcases h with rfl|rfl
    · have hy : D.run c (D.right i) ∉ B :=
        fun h => hn ⟨hz,(closed hc _).mp h⟩
      rw [hg.left] at ha
      rw [hg.right] at hy
      rw [hg.left,hg.left]
      split_ifs at * <;> first | rfl | contradiction
    have hx : D.run c (D.left i) ∉ B :=
      fun h => hn ⟨(closed hc _).mp h,hz⟩
    rw [hg.right] at ha
    rw [hg.left] at hx
    rw [hg.right,hg.right]
    split_ifs at * <;> first | rfl | contradiction
  exact hb.other z (fun i h => hv ⟨i,.inl h⟩) (fun i h => hv ⟨i,.inr h⟩) a c

end Mott.Wind.Resolvent
