module

public import Sweep.SoftSplit

/-! # The complementary wiring on the full set of retained gates -/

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


def complement (B : Finset α) (c : Toss ι) : Toss ι :=
  fun i => if D.left i ∈ B ∧ D.right i ∈ B then !(c i) else c i

def singleAt (B : Finset α) (z : α) :=
  ∀ i, z = D.left i ∨ z = D.right i → ¬(D.left i ∈ B ∧ D.right i ∈ B)

omit [Fintype ι] [Fintype α] in
theorem complement_pair (hb : D.Built) (c : Toss ι) (hl : D.left i ∈ B) (hr : D.right i ∈ B) :
    D.run (complement D B c) (D.left i) = D.run c (D.right i) ∧
    D.run (complement D B c) (D.right i) = D.run c (D.left i) := by
  obtain ⟨x,y,hg⟩ := hb.pair i
  rw [hg.left,hg.right,hg.right,hg.left]
  simp only [complement,hl,hr,true_and,ite_true]
  cases c i <;> simp

omit [Fintype ι] [Fintype α] in
theorem complement_single (hb : D.Built) (c : Toss ι) (hs : singleAt D B z) :
    D.run (complement D B c) z = D.run c z := by
  by_cases hv : ∃ i, z = D.left i ∨ z = D.right i
  · obtain ⟨i,h⟩ := hv
    obtain ⟨x,y,hg⟩ := hb.pair i
    have ht : complement D B c i = c i := ite_eq_right (hs i h)
    rcases h with rfl|rfl
    · rw [hg.left,hg.left,ht]
    rw [hg.right,hg.right,ht]
  exact hb.other z (fun i h => hv ⟨i,.inl h⟩) (fun i h => hv ⟨i,.inr h⟩) _ _

omit [Fintype ι] [Fintype α] in
theorem split_at (B : Finset α) (z : α) :
    singleAt D B z ∨ ∃ i, D.left i ∈ B ∧ D.right i ∈ B ∧ (z = D.left i ∨ z = D.right i) := by
  by_cases h : singleAt D B z
  · exact .inl h
  unfold singleAt at h
  push Not at h
  obtain ⟨i,hi,hl,hr⟩ := h
  exact .inr ⟨i,hl,hr,hi⟩

omit [Fintype ι] in
theorem complement_closed (hb : D.Built) (hc : mesh (D.run c) P = B) (z : α) :
    D.run (complement D B c) z ∈ B ↔ z ∈ B := by
  rcases split_at D B z with hs|⟨i,hl,hr,h⟩
  · rw [complement_single D hb _ hs,closed hc]
  obtain ⟨h₁,h₂⟩ := complement_pair D hb c hl hr
  rcases h with rfl|rfl
  · rw [h₁,closed hc]; exact iff_of_true hr hl
  rw [h₂,closed hc]; exact iff_of_true hl hr

end Mott.Wind.Resolvent
