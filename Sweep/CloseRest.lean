module

public import Sweep.CloseArc

/-! # All other arcs survive unchanged when one is closed and unmarked -/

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


theorem erase_shard (hn : x ∉ mesh f (P.erase x)) (ha : a ∈ P.erase x) :
    shard f (P.erase x) a = shard f P a := by
  ext z
  rw [mem_shard,mem_shard]
  constructor
  · intro h
    induction h with
    | start => exact .start (mem_of_mem_erase ha)
    | @pass u hu hv ih =>
      apply ih.pass
      intro hz
      have he : f u ≠ x := fun h => hn (by simpa only [h] using mem_mesh.mpr (hu.pass hv).live)
      exact hv (mem_erase.mpr ⟨he,hz⟩)
  intro h
  induction h with
  | start => exact .start ha
  | pass _ hn ih => exact ih.pass fun h => hn (mem_of_mem_erase h)

theorem close_rest (hx : x ∈ P) (hy : nextPin f P x = y) (ha : a ∈ P.erase x) :
    shard (swap x y * f) (P.erase x) a = shard f P a := by
  have hm : y ∈ P := hy ▸ next_mem f hx
  rw [erase_shard ((close_iff hx hm f).mpr hy) ha,close_shard hx hm]

theorem close_parts (hx : x ∈ P) (hy : nextPin f P x = y) :
    mesh (swap x y * f) (P.erase x) ∪ shard f P x = mesh f P ∧
    Disjoint (mesh (swap x y * f) (P.erase x)) (shard f P x) := by
  have hm : y ∈ P := hy ▸ next_mem f hx
  rw [← close_loop hx hy]
  exact ⟨by rw [← add_one,insert_erase hx,close_mesh hx hm],apart ((close_iff hx hm f).mpr hy)⟩

def redirect (π : Perm α) : Switches ι α where
  run c := π * D.run c
  left := D.left
  right := D.right
  toggle i c d he hi := by
    have hf := D.toggle i c d he hi
    exact ⟨congrArg π hf.first,congrArg π hf.second,
      fun z hl hr => congrArg π (hf.other z hl hr)⟩

omit [Fintype ι] [Fintype α] in
theorem redirect_built (hb : D.Built) (π : Perm α) : (redirect D π).Built := by
  refine ⟨hb.first,hb.second,hb.separate,?_,fun z hl hr c d => congrArg π (hb.other z hl hr c d)⟩
  intro i
  obtain ⟨x,y,h⟩ := hb.pair i
  refine ⟨π x,π y,fun c => ?_,fun c => ?_⟩
  · simp only [redirect,Perm.mul_apply,h.left]; cases c i <;> rfl
  simp only [redirect,Perm.mul_apply,h.right]; cases c i <;> rfl

end Mott.Wind.Resolvent
