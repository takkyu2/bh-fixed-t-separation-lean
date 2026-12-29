module

public import Sweep.CurrentLaplace

/-! # Volume-independent current Laplace estimate at fixed positive temperature and large repulsion -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Kernel
variable {L n : ℕ} {v g : ℝ} {j : Label L} {e : Edge L}
  {x y : Config L} {σ : Perm L} {q : Event L → ℝ}

variable (H₀ : Subgroup (Perm L))


theorem field_sign {z : Edge L → ℝ} (h : ∀ x i, z (x,i,false) = -z (x,i,true)) :
    Oriented (draw z) :=
  orientation rfl (fun x i _ => h x i)

theorem exponential (hv : 1 ≤ v) (hg : 10^19 ≤ g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ z : Edge L → ℝ,
      (∀ x i, z (x,i,false) = -z (x,i,true)) → v * ∑ e, z e ^ 2 ≤ 1 →
      ∃ m : ℝ, HasSum (fun n => ∑ a : History L n,
        mass v g a * Real.exp (line (draw z) a.2.2)) m ∧
          m ≤ Real.exp (C * (v * ∑ e, z e ^ 2)) := by
  obtain ⟨C,hc,h⟩ := Mott.Tags.uniform_growth hv hg
  refine ⟨C,hc,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with L hL hl
  let : NeZero L := ⟨hl.ne'⟩
  exact fun _ ho ht => laplace hv (by linarith : 0 < g) hc.le hL ht (field_sign ho)

end Sweep.Current
