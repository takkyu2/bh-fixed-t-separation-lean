module

public import Sweep.MarkGood

/-! # Characterization of the retained components by every possible internal step -/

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

omit [Fintype ι] in
theorem step_choice (hb : D.Built) (hc : mesh (D.run c) P = B) (w : Toss ι)
    (hx : x ∈ B) (hy : D.run w x ∈ B) :
    D.run w x = D.run c x ∨ D.run w x = D.run (complement D B c) x := by
  by_cases ht : ∃ i, x = D.left i ∨ x = D.right i
  · obtain ⟨i,he⟩ := ht
    obtain ⟨y,z,hg⟩ := hb.pair i
    have hl : D.run w (D.left i) = D.run c (D.left i) ∨
        D.run w (D.left i) = D.run c (D.right i) := by
      rw [hg.left,hg.left,hg.right]; split_ifs <;> simp
    have hr : D.run w (D.right i) = D.run c (D.right i) ∨
        D.run w (D.right i) = D.run c (D.left i) := by
      rw [hg.right,hg.right,hg.left]; split_ifs <;> simp
    rcases he with rfl|rfl
    · rcases hl with hh|hh
      · exact .inl hh
      rw [hh] at hy
      exact .inr (hh.trans (complement_pair D hb c hx ((closed hc _).mp hy)).1.symm)
    rcases hr with hh|hh
    · exact .inl hh
    rw [hh] at hy
    exact .inr (hh.trans (complement_pair D hb c ((closed hc _).mp hy) hx).2.symm)
  exact .inl (hb.other x (fun i h => ht ⟨i,.inl h⟩) (fun i h => ht ⟨i,.inr h⟩) w c)

omit [Fintype ι] in
theorem sealed_step (hb : D.Built) (hc : mesh (D.run c) P = B) (hs : sealedPart D B C)
    (w : Toss ι) (hx : x ∈ B) (hy : D.run w x ∈ B) : D.run w x ∈ C ↔ x ∈ C := by
  rcases step_choice D hb hc w hx hy with h|h <;> rw [h]
  · exact (hs c (mesh_invariant (closed hc))).2.1 x
  exact (hs _ (mesh_invariant (complement_closed D hb hc))).2.1 x

omit [Fintype ι] in
theorem sealed_of_step (hb : D.Built) (h : C ⊆ B)
    (hs : ∀ w x, x ∈ B → D.run w x ∈ B → (D.run w x ∈ C ↔ x ∈ C)) : sealedPart D B C := by
  intro c hc
  refine ⟨h,fun z => ?_,fun i hl hr => ?_⟩
  · by_cases hz : z ∈ B
    · exact hs c z hz ((closed hc _).mpr hz)
    exact iff_of_false (fun hu => hz ((closed hc _).mp (h hu))) (fun hu => hz (h hu))
  have he := hs (complement D B c) (D.left i) hl ((complement_closed D hb hc _).mpr hl)
  rw [(complement_pair D hb c hl hr).1,hs c _ hr ((closed hc _).mpr hr)] at he
  exact he.symm

end Mott.Wind.Resolvent
