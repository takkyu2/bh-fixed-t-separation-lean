module

public import Sweep.MarkTrace

/-! # A wiring-independent choice of every sufficiently large connected component -/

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


open Sweep.Chain

variable {L Q : ℕ} {r : ℝ}

variable {s : α → Site L} {q₃ : Axis → α → ℝ} {J t : ℕ}

open Spray

variable (S : Spray α)

def sealedPart (B A : Finset α) :=
  ∀ c, mesh (D.run c) B = B → Isolated D B A c

def corePart (Q : ℕ) (B : Finset α) :=
  B.filter fun z => ∀ A : Finset α, sealedPart D B A → z ∈ A → Q < #A

omit [Fintype ι] in
theorem core_subset (Q : ℕ) (B : Finset α) : corePart D Q B ⊆ B := filter_subset _ _

omit [Fintype ι] in
theorem core_isolated (hc : mesh (D.run c) P = B) (Q : ℕ) :
    Isolated D B (corePart D Q B) c := by
  have hm := mesh_invariant (closed hc)
  refine ⟨core_subset _ _ _,fun z => ?_,fun i hl hr => ?_⟩
  · simp only [corePart,mem_filter,closed hc]
    exact and_congr_right' <| forall_congr' fun A => forall_congr' fun ha => by
      rw [(ha c hm).2.1]
  simp only [corePart,mem_filter,hl,hr,true_and]
  exact forall_congr' fun A => forall_congr' fun ha => by rw [(ha c hm).2.2 i hl hr]

omit [Fintype ι] in
theorem short_excluded (hc : mesh (D.run c) P = B) (h : z ∈ B \ corePart D Q B) :
    #(loop (D.run c) z) ≤ Q := by
  obtain ⟨hz,hn⟩ := mem_sdiff.mp h
  by_contra! hu
  refine hn (mem_filter.mpr ⟨hz,fun A ha hz' => hu.trans_le (card_le_card ?_)⟩)
  intro y hy
  exact follow hz' (mem_loop.mp hy) fun x => ((ha c (mesh_invariant (closed hc))).2.1 x).mpr

def skipped (Q : ℕ) (c : Toss ι) (P : Finset α) :=
  (univ \ mesh (D.run c) P).filter fun z =>
    z ∉ corePart D Q (mesh (D.run c) P ∪ loop (D.run c) z)

omit [Fintype ι] in
theorem short_skipped (h : z ∈ skipped D Q c P) : #(loop (D.run c) z) ≤ Q := by
  exact short_excluded D (add_one (D.run c) P z)
    (mem_sdiff.mpr ⟨mem_union_right _ (own _ _),(mem_filter.mp h).2⟩)

omit [Fintype ι] in
theorem skipped_closed (Q : ℕ) (c : Toss ι) (P : Finset α) :
    mesh (D.run c) (skipped D Q c P) = skipped D Q c P := by
  apply mesh_invariant
  intro z
  have h : (D.run c).SameCycle z (D.run c z) := by
    exact mem_loop.mp ((loop_closed (listed _ z) z).mpr (own _ _))
  simp only [skipped,mem_filter,Finset.mem_sdiff,mem_univ,
    closed (f := D.run c) (P := P) rfl,← loop_eq h,(core_isolated D (add_one _ _ _) Q).2.1]

end Mott.Wind.Resolvent
