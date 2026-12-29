module

public import Sweep.DrainSizes

/-! # Centering error summed over the residual arcs -/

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

variable (G : TestSet α) {ρ : ℝ} {F : ℕ}


def ordinary (f : Perm α) (P : Finset α) (F : ℕ) := ∀ z ∈ P, #(shard f P z) ≤ F

omit [Fintype ι] in
theorem remnant_short (hx : x ∈ P) (hF : ordinary (D.run c) P F) :
    ordinary ((reconnect D P x c).run c) (P.erase x) F := by
  intro a ha
  change #(shard (swap x (nextPin (D.run c) P x) * (D.run c)) (P.erase x) a) ≤ F
  rw [close_rest hx rfl ha]
  exact hF a (mem_of_mem_erase ha)

omit [Fintype ι] in
theorem drain_arc (hg : G.cap) (hc : mesh (D.run c) P = B)
    (he : corePart D m B = C) (hx : x ∈ P) (hF : ordinary (D.run c) P F)
    (hρ : C = ∅ ∨ (F:ℝ) ≤ ρ*#C) (hp : 0 ≤ ρ) :
    let A := shard (D.run c) P x
    G.mass A ≤ 2*G.weigh (fun p => flow (drain p C) A^2) +
      (#(A ∩ C):ℝ)*(2*ρ/(#C:ℝ)*G.mass C) + #A * (48019 * (m:ℝ)) := by
  intro A
  by_cases ha : x ∈ C
  · have hs : A ⊆ C := by
      intro z hz
      refine follow ha (mem_shard.mp hz).same ?_
      subst C
      exact fun y => ((core_isolated D hc m).2.1 y).mpr
    rw [inter_eq_left.mpr hs]
    refine (drain_share G hs ?_ hp).trans (le_add_of_nonneg_right (by positivity))
    rcases hρ with h|h
    · rw [h] at ha; contradiction
    exact (Nat.cast_le.mpr (hF x hx)).trans h
  have hm : #A ≤ m := by
    have hh : x ∈ B \ corePart D m B := mem_sdiff.mpr
      ⟨hc ▸ marked _ _ hx,by rwa [he]⟩
    refine (card_le_card ?_).trans (short_excluded D hc hh)
    exact fun _ hz => mem_loop.mpr (mem_shard.mp hz).same
  have hv := G.pos (F := fun p => flow (drain p C) A^2) (fun _ => sq_nonneg _)
  have hm' := G.nonneg C
  refine (hg A).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  have ht : (#A:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg #A)]

omit [Fintype ι] in
theorem drain_all (hg : G.cap) (hc : mesh (D.run c) P = B)
    (he : corePart D m B = C) (hF : ordinary (D.run c) P F)
    (hρ : C = ∅ ∨ (F:ℝ) ≤ ρ*#C) (hp : 0 ≤ ρ) :
    G.weigh (arcPower (D.run c) P) ≤
      2*G.weigh (fun p => arcPower (D.run c) P (drain p C)) +
      2*ρ*G.mass C + #B * (48019 * (m:ℝ)) := by
  have hs : C ⊆ B := he ▸ core_subset _ _ _
  rw [G.arc_score]
  have hh := sum_le_sum (s := P) fun _ hx => drain_arc D G hg hc he hx hF hρ hp
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul,← sum_mul,
    shard_count hc hs,shard_all hc] at hh
  refine hh.trans (add_le_add (add_le_add ?_ (restore_mean G C hp)) le_rfl)
  simp only [shard_sum,TestSet.weigh_sum,le_refl]

end Mott.Wind.Resolvent
