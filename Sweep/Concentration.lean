module

public import Sweep.TailScatter

/-! # Convergence in mean square of the long-cycle fraction -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem moving_scatter (hv : 1 ≤ v) (hg : 10^19 ≤ g) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun L => tail v g (k L) L) atTop (𝓝 (θminus v g))) :
    Tendsto (fun L => scatter v g (fraction (L := L) (k L))) atTop (𝓝 0) := by
  have hv' : 0 ≤ v := by linarith
  have hg' : 0 ≤ g := by linarith
  obtain ⟨⟨f,hf,hu⟩,_⟩ := ordinary_limits hv hg
  refine tendsto_order.2 ⟨fun _ hx => Eventually.of_forall fun _ =>
    hx.trans_le (scatter_nonneg hv' hg' _),?_⟩
  intro η hη
  obtain ⟨a,ha⟩ := (hu.eventually (gt_mem_nhds
    (show θminus v g < θminus v g + η/2 by linarith))).exists
  have he := ((fixed_scatter hv hg a).const_mul 2).add (((hf a).sub ht).const_mul 2)
  have he' : 2*0+2*(f a-θminus v g) < η := by linarith
  filter_upwards [hk.eventually (eventually_ge_atTop a),he.eventually (gt_mem_nhds he')]
    with L hL ht'
  exact (step_scatter hv' hg' hL L).trans_lt ht'

theorem mean_square (hv : 1 ≤ v) (hg : 10^19 ≤ g) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun L => tail v g (k L) L) atTop (𝓝 (θminus v g))) :
    Tendsto (fun L => avg v g (fun σ : Perm L => (fraction (k L) σ - θminus v g)^2))
      atTop (𝓝 0) := by
  have hu := (moving_scatter hv hg hk ht).add ((ht.sub_const (θminus v g)).pow 2)
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at hu
  exact hu.congr (fun L => (center_scatter (by linarith : 0 ≤ v) (by linarith : 0 ≤ g)
    (fraction (L := L) (k L)) (θminus v g)).symm)

theorem square_mean (hv : 1 ≤ v) (hg : 10^19 ≤ g) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop)
    (ht : Tendsto (fun L => tail v g (k L) L) atTop (𝓝 (θminus v g))) :
    Tendsto (fun L => avg v g (fun σ : Perm L => fraction (k L) σ ^ 2))
      atTop (𝓝 (θminus v g ^ 2)) := by
  have hu := (moving_scatter hv hg hk ht).add (ht.pow 2)
  rw [zero_add] at hu
  refine hu.congr fun L => ?_
  rw [scatter_eq (by linarith : 0 ≤ v) (by linarith : 0 ≤ g)]
  exact sub_add_cancel _ _

end Sweep

