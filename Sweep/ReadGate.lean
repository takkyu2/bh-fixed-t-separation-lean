module

public import Sweep.ReadPort

/-! # The presence of an exchange at one stamp is a local membership test -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags
variable {τ : Type} {L M P K n m p d κ R : ℕ} [NeZero K] {cal : Calendar τ m d}
  {A A' : FilmBag L K n m} {t : Stamp n m} {x y : Site L} {k : ℕ}


def pulse (x y : Site L) (t : Stamp n m) (g k : ℕ) : Trip (Site L) n m :=
  ⟨x,y,t,stampOf n m (serial t + g),k⟩

def GateAt (hk : 2 ≤ K) (cal : Calendar τ m d) (A : FilmBag L K n m) (t : Stamp n m)
    (x y : Site L) :=
  ∃ a : τ, ∃ v : Detail n d, t = (cal.layer a,v.1) ∧
    let z := (pulse x y t (v.2.1.val+1) v.2.2.val).film hk
    (t.1,x) ∈ support z ∧ z ∈ A

theorem gate_congr (hk : 2 ≤ K) (he : ∀ z, (t.1,x) ∈ support z → (z ∈ A ↔ z ∈ A')) :
    GateAt hk cal A t x y ↔ GateAt hk cal A' t x y := by
  refine exists_congr fun a => exists_congr fun v => and_congr_right' ?_
  exact and_congr_right (fun h => he _ h)

variable (B : Book τ L K n m p d)

theorem gate_piece (i : B.Mark) :
    GateAt B.two B.cal B.bag (B.path i).a (B.path i).x (B.path i).y :=
  ⟨i.val.1,i.val.2.2,rfl,(B.covers_iff i).mp (B.covers_at i (.inl rfl)),i.property⟩

theorem of_gate (h : GateAt B.two B.cal B.bag t x y)
    (hy : y ∈ (cubicGraph L).hood x) (hne : y ≠ x) :
    ∃ i : B.Mark, (B.path i).a = t ∧ (B.path i).x = x ∧ (B.path i).y = y := by
  obtain ⟨a,v,rfl,_,hv⟩ := h
  obtain ⟨e,he,rfl⟩ := mem_image.mp ((mem_insert.mp hy).resolve_left hne)
  obtain ⟨_,rfl⟩ := mem_filter.mp he
  exact ⟨⟨(a,e,v),hv⟩,rfl,rfl,rfl⟩

end Mott.Spatial
