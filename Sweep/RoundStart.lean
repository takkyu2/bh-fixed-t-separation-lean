module

public import Sweep.CoverCost
public import Sweep.VisitLength

/-! # Rounding a stopped prefix outward to the next fine mark -/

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
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}




def startsAt (f : Perm α) (P U : Finset α) (n : ℕ) (x : α) :=
  Mott.Marks.start f P n x ∩ U

def rounded (f : Perm α) (P U : Finset α) (n : ℕ) (x : α) :=
  spanUnion f U (startsAt f P U n x)

theorem prefix_below (hx : x ∈ P) (h : P ⊆ U) :
    Mott.Marks.start f P n x ⊆ rounded f P U n x := by
  intro z hz
  obtain ⟨i,hi,hr,rfl⟩ := start_mem.mp hz
  clear hz
  induction i with
  | zero =>
    exact mem_biUnion.mpr ⟨x,mem_inter.mpr ⟨start_mem.mpr ⟨0,hi,hr,rfl⟩,h hx⟩,shard_self f (h hx)⟩
  | succ i ih =>
    by_cases hu : (f^(i+1)) x ∈ U
    · exact mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨start_mem.mpr ⟨_,hi,hr,rfl⟩,hu⟩,shard_self f hu⟩
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp (ih (by omega) (hr.shorter i.le_succ))
    rw [pow_succ',Perm.mul_apply] at hu ⊢
    exact mem_biUnion.mpr ⟨a,ha,mem_shard.mpr ((mem_shard.mp he).pass hu)⟩

omit [Fintype α] in
theorem prefix_continue (hz : z ∈ Mott.Marks.start f P n x) (hn : f z ∉ P)
    (he : z ≠ (f^(n-1)) x) : f z ∈ Mott.Marks.start f P n x := by
  obtain ⟨i,hi,hr,rfl⟩ := start_mem.mp hz
  have ht : i+1 < n := by
    by_contra hh
    exact he (by rw [show i = n-1 by omega])
  refine start_mem.mpr ⟨i+1,ht,?_,by rw [pow_succ',Perm.mul_apply]⟩
  intro l hl hk
  rcases eq_or_lt_of_le hk with rfl|h
  · rwa [pow_succ',Perm.mul_apply]
  exact hr _ hl (by omega)

theorem prefix_cross (h : P ⊆ U) (ha : a ∈ startsAt f P U n x)
    (hz : z ∈ shard f U a) (hn : z ∉ Mott.Marks.start f P n x) :
    (f^(n-1)) x ∈ shard f U a := by
  by_contra he
  apply hn
  have ht := mem_shard.mp hz
  clear hz hn
  induction ht with
  | start => exact (mem_inter.mp ha).1
  | pass hr hu ih =>
    exact prefix_continue ih (mt (fun h' => h h') hu)
      (fun hh => he (hh ▸ mem_shard.mpr hr))

end Mott.Wind.Resolvent
