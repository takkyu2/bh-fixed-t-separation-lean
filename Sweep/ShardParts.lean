module

public import Sweep.Shard

/-! # The partition into marked segments and unmarked cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


variable {U T V A : Finset α} {h j k m : ℕ} {i : α}


def fragments (f : Perm α) (P : Finset α) := P.image (shard f P) ∪ dark f P

theorem shard_in (f : Perm α) (hx : x ∈ P) : shard f P x ∈ fragments f P :=
  mem_union_left _ (mem_image_of_mem _ hx)

theorem fragment_cases (h : B ∈ fragments f P) :
    (∃ x ∈ P, shard f P x = B) ∨ B ∈ dark f P :=
  (mem_union.mp h).imp_left mem_image.mp

theorem fragment_pair (h : B ∈ fragments f P) :
    ∃ x y, B = shard f {x,y} x ∧ Disjoint (B.erase x) P := by
  rcases fragment_cases h with ⟨x,hx,rfl⟩|h
  · refine ⟨x,_,shard_pair hx f,disjoint_left.mpr fun y hy hy' => ?_⟩
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hy
    exact h₁ ((mem_shard.mp h₂).stop hy').symm
  obtain ⟨hh,hp⟩ := mem_filter.mp h
  obtain ⟨x,_,rfl⟩ := mem_image.mp hh
  exact ⟨x,x,by simp [shard_one],hp.mono_left (erase_subset _ _)⟩

theorem fragment_unique (h : B ∈ fragments f P) (h' : C ∈ fragments f P)
    (hx : x ∈ B) (hy : x ∈ C) : B = C := by
  rcases fragment_cases h with ⟨b,_,rfl⟩|h <;>
    rcases fragment_cases h' with ⟨a,_,rfl⟩|h'
  · rw [(mem_shard.mp hx).unique (mem_shard.mp hy)]
  · exact (disjoint_left.mp (dark_off h') (shard_subset _ _ _ hx) hy).elim
  · exact (disjoint_left.mp (dark_off h) (shard_subset _ _ _ hy) hx).elim
  exact (identify (mem_filter.mp h).1 hx).symm.trans (identify (mem_filter.mp h').1 hy)

theorem fragment_at (f : Perm α) (P : Finset α) (x : α) :
    ∃ B ∈ fragments f P, x ∈ B := by
  by_cases h : Live f P x
  · obtain ⟨u,hu⟩ := h.arc
    exact ⟨_,shard_in f hu.mem,mem_shard.mpr hu⟩
  exact ⟨loop f x,mem_union_right _ (mem_filter.mpr ⟨listed _ _,(no_pin _ _ _).mpr h⟩),own _ _⟩

theorem fragment_away (h : B ∈ fragments f P) (hx : x ∈ B) (hn : f x ∉ P) :
    f x ∈ B := by
  rcases fragment_cases h with ⟨b,_,rfl⟩|h
  · exact mem_shard.mpr ((mem_shard.mp hx).pass hn)
  exact (loop_closed (mem_filter.mp h).1 x).mpr hx

theorem fragment_bound (h : B ∈ fragments f P) (hx : x ∈ B)
    (hP : P ⊆ U) : shard f U x ⊆ B := by
  intro y hy
  have hh := mem_shard.mp hy
  clear hy
  induction hh with
  | start => exact hx
  | pass _ hn ih => exact fragment_away h ih (mt (fun hy => hP hy) hn)

theorem fragment_split (h : B ∈ fragments f P) (hP : P ⊆ U)
    (hd : ¬Disjoint B U) (q : α → ℝ) :
    flow q B = ∑ x ∈ B ∩ U, flow q (shard f U x) := by
  have hl (y : α) (hy : y ∈ B) : Live f U y := by
    rcases fragment_cases h with ⟨b,_,rfl⟩|h
    · exact (mem_shard.mp hy).live.mono hP
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hd
    rw [← identify (mem_filter.mp h).1 hx] at hy
    exact ⟨x,hx',mem_loop.mp hy⟩
  have hh : (B ∩ U).biUnion (shard f U) = B := by
    ext y
    rw [mem_biUnion]
    refine ⟨fun ⟨x,hx,hy⟩ => fragment_bound h (mem_inter.mp hx).1 hP hy,fun hy => ?_⟩
    obtain ⟨x,hx⟩ := (hl y hy).arc
    obtain ⟨A,ha,hm⟩ := fragment_at f P x
    rw [fragment_unique ha h (fragment_bound ha hm hP (mem_shard.mpr hx)) hy] at hm
    exact ⟨x,mem_inter.mpr ⟨hm,hx.mem⟩,mem_shard.mpr hx⟩
  unfold flow
  conv_lhs => rw [← hh]
  rw [sum_biUnion]
  exact fun x _ y _ hxy => disjoint_left.mpr fun _ hx hy =>
    hxy ((mem_shard.mp hx).unique (mem_shard.mp hy))

theorem fragment_untouched (h : B ∈ fragments f P) (hP : P ⊆ U)
    (hd : Disjoint B U) : B ∈ dark f U := by
  rcases fragment_cases h with ⟨b,hb,rfl⟩|h
  · exact (disjoint_left.mp hd (shard_self _ hb) (hP hb)).elim
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,hd⟩

end Mott.Wind.Resolvent
