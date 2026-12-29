module

public import Sweep.FarUnlit
public import Sweep.TagLocal

/-! # Spatial truncation of the loop membership test -/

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


def room (Q t : ℕ) := Patch.width t ^ 3 * Q

theorem crowded_near (hq : Crowded s Q) (ht : Patch.width t ≤ L)
    (y : Site L) (hz : ∀ x ∈ B, separation y (s x) ≤ t) : #B ≤ room Q t := by
  let A := Tags.ball y t
  let U (z : Site L) := @Finset.filter α (fun x => s x = z) (fun _ => Classical.propDecidable _) univ
  have h : B ⊆ A.biUnion U := fun a ha =>
    mem_biUnion.mpr ⟨s a, Tags.mem_ball.mpr (hz a ha), by unfold U; simp only [mem_filter,mem_univ,and_self]⟩
  have he : #A ≤ Patch.width t ^ 3 := by
    simpa only [A,Patch.sheet,card_product,card_univ,Fintype.card_fin,zero_add,one_mul]
      using Tags.ball_count ht y 0
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  calc
    ∑ i ∈ A, #(U i) ≤ ∑ _ ∈ A, Q := sum_le_sum fun i _ => by exact hq i
    _ ≤ room Q t := by simpa [room] using Nat.mul_le_mul_right Q he

def lasting (f : Perm α) (n : ℕ) := univ.filter fun x => n < #(loop f x)

@[simp] theorem mem_lasting : x ∈ lasting f n ↔ n < #(loop f x) := by simp [lasting]

theorem lasting_invariant (f : Perm α) (n : ℕ) : mesh f (lasting f n) = lasting f n := by
  ext x
  refine ⟨fun h => ?_,fun h => mem_mesh.mpr ⟨x,h,.rfl⟩⟩
  obtain ⟨y,hy,he⟩ := mem_mesh.mp h
  rw [mem_lasting,← loop_eq he]
  exact mem_lasting.mp hy

theorem lasting_far (hq : Crowded s Q) (ht : Patch.width (t^2) ≤ L)
    (hx : x ∈ lasting f (room Q (t^2))) : reachableFar f univ s t x := by
  by_contra he
  refine (not_le.mpr (mem_lasting.mp hx)) (crowded_near hq ht (s x) ?_)
  intro y hy
  by_cases ha : y ∈ shard f univ x
  · rw [(mem_shard.mp ha).stop (mem_univ _),sep_self]
    exact Nat.zero_le _
  exact close_complement he hy ha

end Mott.Wind.Resolvent
