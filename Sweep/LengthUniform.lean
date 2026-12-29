module

public import Sweep.LengthLimit

/-! # Uniform straight-line law above the microscopic boundary layer -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open PD3 MeasureTheory

namespace Length
variable {a b c x θ ε : ℝ} {k : ℕ} {φ ψ : ℝ → ℝ}

theorem beyond (v g : ℝ) (h : L^3 ≤ k) : tail v g k L = 0 := by
  have ht (σ : Perm L) (j : Label L) : ¬k < (orbit σ j).card :=
    not_lt.mpr ((card_le_univ _).trans ((Fintype.card_fin _).le.trans h))
  simp [tail,fraction,ht]

theorem uniform (hv : 0 ≤ v) (hg : 0 ≤ g) (ht : θminus v g ∈ Set.Icc (0:ℝ) 1)
    (he : θminus v g = θplus v g) (hs : SuccessorLaw v g) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ L ≥ M, ∀ k ≥ M,
      |tail v g k L - max (θminus v g - ratio k L) 0| < ε := by
  by_contra! hn
  choose N hN k hk hb using hn
  have hu (i : ℕ) : ratio (k (i+1)) (N (i+1)) ∈ Set.Icc (0:ℝ) 1 := by
    have h₀ : 0 < N (i+1) := Nat.succ_pos i |>.trans_le (hN (i+1))
    have h₁ : 0 < ((N (i+1)^3:ℕ):ℝ) := by positivity
    have h : k (i+1) ≤ N (i+1)^3 := by
      by_contra! h
      have hm : 1 ≤ ratio (k (i+1)) (N (i+1)) :=
        (one_le_div h₁).mpr (by exact_mod_cast h.le)
      have hx := hb (i+1)
      rw [beyond _ _ h.le,max_eq_right (sub_nonpos.mpr (ht.2.trans hm)),sub_zero,abs_zero] at hx
      exact (not_le_of_gt hε) hx
    exact ⟨div_nonneg (by positivity) h₁.le,(div_le_one h₁).mpr (by exact_mod_cast h)⟩
  obtain ⟨a,ha,f,hf,ht'⟩ := isCompact_Icc.tendsto_subseq
    (x := fun i => ratio (k (i+1)) (N (i+1))) hu
  let F := fun i => f i + 1
  have hF : Tendsto F atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ _) hf.tendsto_atTop
  have t := moving hv hg ht he hs ((tendsto_atTop_mono hk tendsto_id).comp hF)
    ((tendsto_atTop_mono hN tendsto_id).comp hF) ha.1 ht'
  have hz := (t.sub ((ht'.const_sub (θminus v g)).max (tendsto_const_nhds (x := 0)))).abs
  rw [sub_self,abs_zero] at hz
  obtain ⟨i,hi⟩ := (hz.eventually (gt_mem_nhds hε)).exists
  exact not_lt_of_ge (hb (F i)) hi

end Length

end Sweep
