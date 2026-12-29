module

public import Sweep.TouchTotal

/-! # Eliminating the row means by transposition and normalization -/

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




theorem share_error {X Y e a v w : ℝ} (h : |X - a*w| ≤ e) (k : |Y - a*v| ≤ e)
    (hv : 0 < v) (hw : 0 ≤ w) (hle : w ≤ v) :
    |X - Y*(w/v)| ≤ 2*e := by
  have ht : |(Y - a*v)*(w/v)| ≤ e := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hw hv.le)]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hv).mpr hle)).trans k
  have he : X - Y*(w/v) = X - a*w - (Y - a*v)*(w/v) := by field_simp; ring
  rw [he,two_mul]
  exact (abs_sub _ _).trans (add_le_add h ht)

theorem share_symmetric {X Y Z e a b v u w : ℝ}
    (h : |X - a*w| ≤ e) (k : |Y - a*v| ≤ e)
    (i : |Y - b*u| ≤ e) (j : |Z - b*v| ≤ e)
    (hv : 0 < v) (hu : 0 ≤ u) (hw : 0 ≤ w) (hu' : u ≤ v) (hw' : w ≤ v) :
    |X - Z/v^2*u*w| ≤ 4*e := by
  have ht := share_error h k hv hw hw'
  have hs : |(Y - Z*(u/v))*(w/v)| ≤ 2*e := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hw hv.le)]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hv).mpr hw')).trans
      (share_error i j hv hu hu')
  have he : X - Z/v^2*u*w = X - Y*(w/v) + (Y - Z*(u/v))*(w/v) := by ring
  rw [he,show 4*e = 2*e + 2*e by ring]
  exact (abs_add_le _ _).trans (add_le_add ht hs)

def spanUnion (f : Perm α) (P A : Finset α) := A.biUnion (shard f P)

theorem span_separate (f : Perm α) (P A : Finset α) :
    (A : Set α).PairwiseDisjoint (shard f P) :=
  fun _ _ _ _ hxy => disjoint_left.mpr fun _ hx hy =>
    hxy ((mem_shard.mp hx).unique (mem_shard.mp hy))

theorem span_count (f : Perm α) (P A : Finset α) :
    (∑ x ∈ A, spanSize f P x) = #(spanUnion f P A) := by
  rw [spanUnion,card_biUnion (span_separate f P A),Nat.cast_sum]
  rfl

theorem span_all (f : Perm α) (P : Finset α) : spanUnion f P P = mesh f P := by
  ext z
  rw [spanUnion,mem_biUnion,mem_mesh]
  refine ⟨fun ⟨x,_,h⟩ => (mem_shard.mp h).live,fun h => ?_⟩
  obtain ⟨x,hx⟩ := h.arc
  exact ⟨x,hx.mem,mem_shard.mpr hx⟩

theorem span_subset (f : Perm α) (P A : Finset α) : spanUnion f P A ⊆ mesh f P := by
  intro z hz
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hz
  exact shard_subset _ _ _ hx

end Mott.Wind.Resolvent
