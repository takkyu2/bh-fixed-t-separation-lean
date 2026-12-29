module

public import Sweep.WitnessPrice

/-! # Geometry of the one possibly exceptional child of a winding arc -/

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

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet




def wide (f : Perm α) (s : α → Site L) (t : ℕ) (q : α → ℝ) : Prop :=
  ∀ x y, y ∈ loop f x → q y ≠ 0 → ∃ z ∈ loop f x, 2*t^2+1 ≤ separation (s x) (s z)

omit [Fintype ι] in
theorem field_wide (hf : Embedded D s q₃) (hl : 16*t^2+3 ≤ L)
    (a : Toss ι × Toss α) (i : Axis) (η : ℝ) (Q m F : ℕ) :
    wide (D.run a.1) s t (darkField D η s Q m F a (q₃ i)) := by
  intro x y hy h
  have hn : flow (q₃ i) (loop (D.run a.1) x) ≠ 0 := by
    intro he
    rw [darkField,← loop_eq (mem_loop.mp hy),ite_eq_right (fun hh => hh.2 he)] at h
    exact h rfl
  by_contra! hh
  let C := loop (D.run a.1) x
  have ha (z) (hz : z ∈ C) : 8 * separation (s x) (s z) ≤ L := by
    have := hh z hz
    omega
  refine hn (exact_zero D (p := Sweep.Chain.height s i x) (C := C)
    ?_ (mesh_invariant (loop_closed (listed _ _))) (Subset.refl _))
  intro w u hu hv
  apply height_eq (ha u hu) (ha _ hv) (by omega : 2*1 < L) (hf.1 w u)
  obtain ⟨he,k,hk⟩ := hf.2 i w u
  exact ⟨by simpa using he,k,hk⟩

omit [NeZero L] in
theorem close_complement (h : ¬reachableFar f P s t x)
    (hz : z ∈ loop f x) (hn : z ∉ shard f P x) : separation (s x) (s z) ≤ t^2 := by
  rw [sep_symm]
  by_contra! hh
  exact h (mem_mesh.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hn,hh⟩,(mem_loop.mp hz).symm⟩)

omit [NeZero L] in
theorem wide_unique (hw : wide f s t q) (hy : y ∈ P) (he : y ∈ loop f x)
    (ha : ¬reachableFar f P s t x) (hb : ¬reachableFar f P s t y)
    (hu : a ∈ loop f x) (hq : q a ≠ 0) : x = y := by
  by_contra hn
  have hxy := close_complement ha he (fun h => hn ((mem_shard.mp h).stop hy))
  obtain ⟨z,hz,hf⟩ := hw x a hu hq
  have hz' : z ∈ shard f P x := by
    by_contra hh
    have := close_complement ha hz hh
    omega
  have hzy : z ∉ shard f P y := fun h => hn ((mem_shard.mp hz').unique (mem_shard.mp h))
  rw [loop_eq (mem_loop.mp he)] at hz
  have hv := (sep_triangle _ _ _).trans (Nat.add_le_add hxy (close_complement hb hz hzy))
  omega

end Mott.Wind.Resolvent
