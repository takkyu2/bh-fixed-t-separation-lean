module

public import Sweep.ReadMix

/-! # Transporting the slot observations along an embedding of the space of films -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags
variable {τ : Type} {L M P K n m p d κ R : ℕ} [NeZero K] {cal : Calendar τ m d}
  {A A' : FilmBag L K n m} {t : Stamp n m} {x y : Site L} {k : ℕ}

open Book
variable {ξ ξ' : Noise L K n m} {hk : 2 ≤ K} {hl : width R ≤ L} {u : Site L}

variable (e : Site L ↪ Site M) [NeZero L]


omit [NeZero L] in
theorem support_at (z : Film (Site L) K n m) (t : Stamp n m) (x : Site L) :
    (t.1,e x) ∈ support (fill e z) ↔ (t.1,x) ∈ support z := by
  rw [support_fill,← cell_apply,Finset.mem_map']

omit [NeZero L] in
theorem column_map (z : Film (Site L) K n m) (t : Stamp n m) (x y : Site L) (k : ℕ) :
    Column (fill e z) t (e x) k (e y) ↔ Column z t x k y := by
  rw [Column,atTime,fill,layer_at,Column,atTime]
  exact exists_congr fun _ => e.injective.eq_iff

theorem seated_map (A : FilmBag L K n m) (t : Stamp n m) (x y : Site L) (k : ℕ) :
    Seated (A.map (embed e K n m)) t (e x) k (e y) ↔ Seated A t x k y := by
  have he (P : Film (Site M) K n m → Prop) :
      (∃ z ∈ A.map (embed e K n m), P z) ↔ ∃ z ∈ A, P (fill e z) := by
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
      exact ⟨u,hu,h⟩
    rintro ⟨z,hz,h⟩
    exact ⟨_,mem_map.mpr ⟨_,hz,rfl⟩,h⟩
  rw [Seated,Seated,he (fun z => (t.1,e x) ∈ support z ∧ Column z t (e x) k (e y)),
    he (fun z => (t.1,e x) ∈ support z)]
  simp only [support_at e _ t x,column_map,e.injective.eq_iff]

end Mott.Spatial
