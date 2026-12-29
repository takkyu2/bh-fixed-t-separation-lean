module

public import Sweep.ShardBound

/-! # Closing one outgoing marked arc by transposing its two ends -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


variable {U T V A : Finset α} {h j k m : ℕ} {i : α}


omit [Fintype α] in
theorem pin_swap (hx : x ∈ P) (hy : y ∈ P) (z : α) : swap x y z ∈ P ↔ z ∈ P := by
  by_cases ha : z = x
  · simp [ha,hx,hy]
  by_cases hb : z = y
  · simp [hb,hx,hy]
  rw [swap_apply_of_ne_of_ne ha hb]

omit [Fintype α] in
theorem moved_arc (hx : x ∈ P) (hy : y ∈ P) (ha : Arc f P a z) :
    Arc (swap x y * f) P a z := by
  induction ha with
  | start h => exact .start h
  | @pass u _ hn ih =>
    have he : (swap x y * f) u = f u :=
      swap_apply_of_ne_of_ne (fun h => hn (h ▸ hx)) (fun h => hn (h ▸ hy))
    simpa only [he] using ih.pass (by rwa [he])

theorem close_shard (hx : x ∈ P) (hy : y ∈ P) (f : Perm α) (a : α) :
    shard (swap x y * f) P a = shard f P a := by
  ext z
  rw [mem_shard,mem_shard]
  refine ⟨fun h => ?_,moved_arc hx hy⟩
  simpa only [← mul_assoc,Equiv.swap_mul_self,one_mul] using moved_arc hx hy h

theorem close_mesh (hx : x ∈ P) (hy : y ∈ P) (f : Perm α) :
    mesh (swap x y * f) P = mesh f P := by
  ext z
  rw [mem_mesh,mem_mesh]
  constructor
  · intro h
    obtain ⟨a,ha⟩ := h.arc
    exact (mem_shard.mp ((close_shard hx hy f a) ▸
      (mem_shard.mpr ha : z ∈ shard (swap x y * f) P a))).live
  intro h
  obtain ⟨a,ha⟩ := h.arc
  exact (moved_arc hx hy ha).live

theorem close_next (hx : x ∈ P) (hy : y ∈ P) (f : Perm α) (ha : a ∈ P) :
    nextPin (swap x y * f) P a = swap x y (nextPin f P a) := by
  apply (next_arrival _ ha).unique
  refine ⟨(pin_swap hx hy _).mpr (next_mem _ ha),?_⟩
  rw [show (swap x y * f).symm (swap x y (nextPin f P a)) = f.symm (nextPin f P a) by
    apply (Equiv.swap x y * f).injective
    rw [apply_symm_apply,Perm.mul_apply,apply_symm_apply]]
  exact moved_arc hx hy (next_arrival f ha).2

theorem close_iff (hx : x ∈ P) (hy : y ∈ P) (f : Perm α) :
    x ∉ mesh (swap x y * f) (P.erase x) ↔ nextPin f P x = y := by
  have hd : Disjoint ({x} : Finset α) (P.erase x) := by simp
  have he : x ∉ mesh (swap x y * f) (P.erase x) ↔ nextPin (swap x y * f) P x = x := by
    simpa [singleton_union,insert_erase hx] using (avoids_iff (f := swap x y * f) hd)
  rw [he,close_next hx hy f hx,← Equiv.eq_symm_apply]
  simp

theorem close_loop (hx : x ∈ P) (hy : nextPin f P x = y) :
    loop (swap x y * f) x = shard f P x := by
  have hm := hy ▸ next_mem f hx
  conv_rhs => rw [← close_shard hx hm,shard_pair hx]
  rw [close_next hx hm f hx,hy,swap_apply_right,insert_eq_of_mem (mem_singleton_self _),shard_one]

end Mott.Wind.Resolvent
