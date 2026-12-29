module

public import Sweep.CloseArc

/-! # Interchange the switches inside two identical retained sets -/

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


variable {d : Toss ι} {U : Finset α}


theorem shard_same (he : ∀ z ∈ shard f P a, f z = g z) :
    shard f P a = shard g P a := by
  ext z
  rw [mem_shard,mem_shard]
  refine ⟨fun h => h.transfer fun u hu => he u (mem_shard.mpr hu),fun h => ?_⟩
  induction h with
  | start h => exact .start h
  | @pass t _ hn ih =>
    rw [← he t (mem_shard.mpr ih)] at hn ⊢
    exact ih.pass hn

theorem mesh_same (hc : mesh f P = B) (he : ∀ z ∈ B, f z = g z) :
    mesh g P = B := by
  have hh (a) : shard f P a = shard g P a :=
    shard_same fun z hz => he z (hc ▸ shard_subset _ _ _ hz)
  subst B
  ext z
  rw [mem_mesh,mem_mesh]
  constructor
  · intro h
    obtain ⟨a,ha⟩ := h.arc
    have hz := mem_shard.mpr ha
    rw [← hh] at hz
    exact (mem_shard.mp hz).live
  intro h
  obtain ⟨a,ha⟩ := h.arc
  have hz := mem_shard.mpr ha
  rw [hh] at hz
  exact (mem_shard.mp hz).live

theorem loop_same (he : ∀ z ∈ loop f x, f z = g z) : loop f x = loop g x := by
  rw [← shard_one,← shard_one]
  exact shard_same (by rwa [shard_one])

def changeSet (B : Finset α) := univ.filter fun i => D.left i ∈ B

omit [Fintype ι] in
theorem outside_gate (hb : D.Built) (hc : mesh (D.run c) P = B) (hd : mesh (D.run d) P = B)
    (hne : c i ≠ d i) : D.left i ∈ B ↔ D.right i ∈ B := by
  obtain ⟨x,y,hg⟩ := hb.pair i
  rw [← closed hc,← closed hd (D.right i),hg.left,hg.right]
  cases he : c i <;> cases hf : d i <;> simp_all only [Bool.false_eq_true,ite_false,ite_true,
    not_true_eq_false,ne_eq,iff_self]

theorem change_values (hb : D.Built) (hc : mesh (D.run c) P = B) (hd : mesh (D.run d) P = B)
    (z : α) : D.run (mix (changeSet D B) c d) z = if z ∈ B then D.run d z else D.run c z := by
  by_cases hv : ∃ i, z = D.left i ∨ z = D.right i
  · obtain ⟨i,h⟩ := hv
    obtain ⟨x,y,hg⟩ := hb.pair i
    have ht : mix (changeSet D B) c d i = if z ∈ B then d i else c i := by
      by_cases he : c i = d i
      · simp [mix,he]
      rcases h with rfl|rfl
      · simp [mix,changeSet]
      simp [mix,changeSet,outside_gate D hb hc hd he]
    rcases h with rfl|rfl
    · rw [hg.left,hg.left,hg.left,ht]
      split <;> rfl
    rw [hg.right,hg.right,hg.right,ht]
    split <;> rfl
  split <;> exact hb.other z (fun i h => hv ⟨i,.inl h⟩) (fun i h => hv ⟨i,.inr h⟩) _ _

end Mott.Wind.Resolvent
