module

public import Sweep.PatchRegion

/-! # Exact matching of polymer configurations in corresponding regions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Patch
set_option synthInstance.maxSize 512

variable {V W Ω Ξ : Type} [DecidableEq V] [DecidableEq W]
    {G : Vicinity V} {H : Vicinity W} {e : V ↪ W} {D A B : Finset V}

variable [Fintype Ω] [Fintype Ξ] [DecidableEq Ω] [DecidableEq Ξ]
    {F : Catalogue V Ω} {J : Catalogue W Ξ} {b : Ω ↪ Ξ}
    {w : Ω → ℝ} {w' : Ξ → ℝ}

structure Copy (F : Catalogue V Ω) (J : Catalogue W Ξ) (e : V ↪ W) (b : Ω ↪ Ξ)
    (D : Finset V) : Prop where
  onDomain : Region F.graph J.graph e D
  support : ∀ p, J.supp (b p) = (F.supp p).map e
  cover : ∀ q, J.supp q ⊆ D.map e → ∃ p, b p = q

namespace Copy
variable (C : Copy F J e b D)
include C

omit [DecidableEq Ω] [DecidableEq Ξ] in
theorem objects (p : Ω) : b p ∈ J.objects (D.map e) ↔ p ∈ F.objects D := by
  rw [J.mem_objects,F.mem_objects,C.support,Finset.map_subset_map]
  exact and_congr_right fun hp => C.onDomain.connected hp

omit [DecidableEq Ω] [DecidableEq Ξ] [Fintype Ω] [Fintype Ξ] in
theorem bans {p q : Ω} (hp : F.supp p ⊆ D) (hq : F.supp q ⊆ D) :
    Disjoint (J.ban (b p)) (J.supp (b q)) ↔ Disjoint (F.ban p) (F.supp q) := by
  rw [Catalogue.ban,C.support,C.support]
  exact C.onDomain.exclude hp hq

theorem holders (P : Finset Ω) : P.map b ∈ J.bags (D.map e) ↔ P ∈ F.bags D := by
  rw [F.mem_bags,J.mem_bags]
  constructor
  · rintro ⟨ho,hd⟩
    have ht : P ⊆ F.objects D :=
      fun p hp => (C.objects p).mp (ho ((Finset.mem_map' b).mpr hp))
    refine ⟨ht,fun p hp q hq he => ?_⟩
    exact (C.bans (F.mem_objects.mp (ht hp)).1 (F.mem_objects.mp (ht hq)).1).mp
      (hd _ ((Finset.mem_map' b).mpr hp) _ ((Finset.mem_map' b).mpr hq)
        (fun h => he (b.injective h)))
  rintro ⟨ho,hd⟩
  refine ⟨?_,?_⟩
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hy
    exact (C.objects p).mpr (ho hp)
  intro x hx y hy he
  obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hy
  exact (C.bans (F.mem_objects.mp (ho hp)).1 (F.mem_objects.mp (ho hq)).1).mpr
    (hd _ hp _ hq (fun h => he (congrArg b h)))

theorem onto {P : Finset Ξ} (hp : P ∈ J.bags (D.map e)) :
    ∃ A ∈ F.bags D, A.map b = P := by
  let A := univ.filter fun p => b p ∈ P
  have ha : A.map b = P := by
    ext q
    rw [Finset.mem_map]
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact (mem_filter.mp hp).2
    intro hq
    obtain ⟨p,rfl⟩ := C.cover q (J.mem_objects.mp ((J.mem_bags.mp hp).1 hq)).1
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hq⟩,rfl⟩
  exact ⟨A,(C.holders _).mp (ha.symm ▸ hp),ha⟩

end Copy
end Mott.Patch

