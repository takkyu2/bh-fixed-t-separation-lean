module

public import Sweep.PoleBound

/-! # A finite linear coefficient bound on all axes and all large integer tori -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile.Setup
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas Schedule Marked
open Wind Wind.Resolvent Sweep.FilmEnergy
variable {v G : ℝ} (B : Setup v G)
include B
set_option exponentiation.threshold 200000

open Scene
variable {a L K : ℕ} [NeZero K] [NeZero L]

variable {b j C : ℕ}


theorem upper :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ L : ℕ in atTop, ∀ i, Sweep.I v G i L / L ≤ A := by
  obtain ⟨a,p,C,h⟩ := B.supply
  obtain ⟨j,hj⟩ := (season_eventually a p C B.m B.w).exists
  refine ⟨Trial.workLimit j + 20,add_pos_of_nonneg_of_pos (Trial.workLimit_nn _)
    (by norm_num),?_⟩
  filter_upwards [B.readings,eventually_ge_atTop C] with L hl hL
  intro i
  have hu := h.1.trans hL
  let : NeZero L := ⟨by omega⟩
  obtain ⟨P,hp⟩ := h.2 L hL (L^3) le_rfl
  obtain ⟨n,⟨hp,hs⟩,hf,hr⟩ := (hp.and ((B.common h P).and (hl _ _ P i))).exists
  exact P.uniform_answer hj hp hs hf hr

end Mott.Profile.Setup
