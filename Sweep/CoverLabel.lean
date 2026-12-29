module

public import Sweep.CoverEdges

/-! # An arc label is locally constant away from pins and cross-arc contacts -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq ι] {p : ℕ}
  {D : Switches ι α} {E : Switches ι β} {Z : Fin p ↪ α} {W : Fin p ↪ β}
  {σ : Toss ι → Wiring p} {u : Toss ι → α → Fin p} {v : Toss ι → β → Fin p}
  {x y : α} {z w : β} {a b : Fin p} {i : ι} {c d : Toss ι}
  {B C P : Finset α} {A T : Finset β}

open Sweep.Chain

variable {L Q J R r M : ℕ} {s : α → Site L} {q₃ : Axis → α → ℝ} {o : Site L}
  {f : α → ℝ} {U : Finset C}


open Mott.Patch
variable {A₁ : Finset α} {h m n k : ℕ} {p₁ p₂ : Site L}

variable {H K : ℕ} {v₁ v₂ : Site L} {l : Site L → α}



variable {F : ℕ} {u : α}


theorem step_mate (hb : D.Built) (c d : Toss ι) (x : α) :
    D.run d x = D.run c x ∨ D.run d x = D.run c (mate D x) := by
  have he : mesh (D.run c) univ = univ := mesh_invariant (by simp)
  rcases step_choice D hb he d (mem_univ x) (mem_univ _) with h|h
  · exact .inl h
  rcases split_at D univ x with ht|⟨i,hl,hr,hx⟩
  · exact .inl (h.trans (complement_single D hb c ht))
  right
  rw [h]
  obtain ⟨h₁,h₂⟩ := complement_pair D hb c hl hr
  obtain ⟨h₃,h₄⟩ := mate_pair D hb i
  rcases hx with rfl|rfl
  · rw [h₁,h₃]
  rw [h₂,h₄]

theorem steady_label (hb : D.Built) (hx : x ∈ mesh (D.run c) P)
    (hy : D.run d x ∈ mesh (D.run c) P) (hr : x ∉ rims D P c)
    (hp : D.run d x ∉ P) (u : α) :
    D.run d x ∈ shard (D.run c) P u ↔ x ∈ shard (D.run c) P u := by
  obtain ⟨a,ha⟩ := (mem_mesh.mp hx).arc
  have ht : Arc (D.run c) P a (D.run d x) := by
    rcases step_mate hb c d x with he|he
    · rw [he] at hp ⊢
      exact ha.pass hp
    rw [he] at hy hp ⊢
    have hg : mate D x ∈ mesh (D.run c) P := (closed rfl _).mp hy
    have hh : mate D x ∈ shard (D.run c) P a := by
      by_contra hn
      exact hr (mem_biUnion.mpr ⟨a,ha.mem,mem_filter.mpr ⟨mem_shard.mpr ha,hg,hn⟩⟩)
    exact (mem_shard.mp hh).pass hp
  rw [mem_shard,mem_shard]
  exact ⟨fun h => h.unique ht ▸ ha,fun h => h.unique ha ▸ ht⟩

theorem steady_near (hb : D.Built) (he : Embedded D s q₃)
    (hp : ∀ x ∈ P ∪ rims D P c, R+1 < separation o (s x)) (u : α) :
    constantHere D (mesh (D.run c) P) s o R (fun x => flag (x ∈ shard (D.run c) P u)) := by
  intro w x hx hy hs
  have hm : x ∉ rims D P c :=
    fun h => not_lt_of_ge (Nat.le_succ_of_le hs) (hp _ (mem_union_right _ h))
  have hn : D.run w x ∉ P := fun h => not_lt_of_ge ((sep_triangle _ (s x) _).trans
    (Nat.add_le_add hs (he.1 w x))) (hp _ (mem_union_left _ h))
  exact congrArg flag (propext (steady_label hb hx hy hm hn u))

end Mott.Wind.Resolvent
