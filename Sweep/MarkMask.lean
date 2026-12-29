module

public import Sweep.MarkSelect

/-! # The dark circuits omitted by the large-component restriction -/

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


open Sweep.Chain

variable {L Q : ℕ} {r : ℝ}

variable {s : α → Site L} {q₃ : Axis → α → ℝ} {J t : ℕ}

open Spray

variable (S : Spray α)

def masked (Q : ℕ) (q : α → ℝ) (B : Finset α) (x : α) : ℝ :=
  if x ∈ corePart D Q B then q x else 0

omit [Fintype ι] in
theorem masked_cycle (h : C ∈ dark (D.run c) P) (Q : ℕ) (q : α → ℝ) :
    let m := masked D Q q (mesh (D.run c) P ∪ C)
    flow m C = flow q C ∨ flow m C = 0 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  have he (z : α) (hz : z ∈ loop (D.run c) x) :
      z ∈ corePart D Q (mesh (D.run c) P ∪ loop (D.run c) x) ↔
        x ∈ corePart D Q (mesh (D.run c) P ∪ loop (D.run c) x) :=
    let hi := (core_isolated D (add_one (D.run c) P x) Q).2.1
    ⟨fun hz' => follow hz' (mem_loop.mp hz).symm fun y => (hi y).mpr,
     fun hx => follow hx (mem_loop.mp hz) fun y => (hi y).mpr⟩
  by_cases hx : x ∈ corePart D Q (mesh (D.run c) P ∪ loop (D.run c) x)
  · exact .inl (sum_congr rfl fun z hz => ite_eq_left ((he z hz).mpr hx))
  exact .inr (sum_eq_zero fun z hz => ite_eq_right (mt (he z hz).mp hx))

omit [Fintype ι] in
theorem masked_total (c : Toss ι) (P : Finset α) (Q : ℕ) (q : α → ℝ) :
    ∑ C ∈ dark (D.run c) P, flow (masked D Q q (mesh (D.run c) P ∪ C)) C =
      flow q univ - flow q (mesh (D.run c) P) - flow q (skipped D Q c P) := by
  let m := fun z => masked D Q q (mesh (D.run c) P ∪ loop (D.run c) z) z
  have he (C : Finset α) (hc : C ∈ dark (D.run c) P) :
      flow (masked D Q q (mesh (D.run c) P ∪ C)) C = flow m C := by
    refine sum_congr rfl fun z hz => ?_
    dsimp only [m]
    rw [identify (mem_filter.mp hc).1 hz]
  rw [sum_congr rfl he,dark_flow]
  unfold flow
  rw [← sum_sdiff_eq_sub (subset_univ (mesh (D.run c) P)),
    ← sum_sdiff_eq_sub (subset_univ (mesh (D.run c) P)),skipped,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [m,masked]; split_ifs <;> simp

omit [Fintype ι] in
theorem masked_cross (c : Toss ι) (P : Finset α) (Q : ℕ) (q : α → ℝ) :
    let f := D.run c
    let B := mesh f P
    let u := fun C => flow (masked D Q q (B ∪ C)) C
    ∑ C ∈ dark f P, flow q (B ∪ C) * u C =
      flow q B * (flow q univ - flow q B - flow q (skipped D Q c P)) +
        ∑ C ∈ dark f P, u C^2 := by
  dsimp only
  rw [← masked_total,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun C hc => ?_
  have hh : flow q (mesh (D.run c) P ∪ C) = flow q (mesh (D.run c) P) + flow q C :=
    sum_union (dark_off hc)
  rw [hh]
  rcases masked_cycle D hc Q q with h|h <;> rw [h] <;> ring

end Mott.Wind.Resolvent
