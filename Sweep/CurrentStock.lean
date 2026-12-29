module

public import Sweep.LoadBounded
public import Sweep.Area

/-! # Pass the exponential occupation bound to continuous time -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue Profile
variable {L m n : ℕ} {r t h w β ε : ℝ}

def probe (a : Site L) : Observable L (L^3) :=
  fun x _ => Real.exp (number (occupation x) a)

def growth (K : LabelKernel (Site L) (L^3)) (a : Site L) :=
  traceOf K (probe a) / symTrace K

theorem measure_growth (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) 0
    (w/((n+1:ℕ):ℝ))) (a : Site L) :
    growth (cubicMesh L (m+1) (n+1) r 0 w) a =
      P.law.eval (fun q => Real.exp (number q.1 a)) := by
  have hi : invariant (probe a) := by intro x τ σ; simp only [probe,occupation_comp]
  rw [← _root_.Mott.Marked.adjust L m n r 0 w,MeshLaw.law,Weighted.unit_eval,tips_total _ ((slice_anonymous _ _ _ _).pow _),
    growth,hi.trace ((slice_anonymous _ _ _ _).pow _)]
  simp only [Weighted.eval,tips,Fintype.sum_prod_type,probe,occupation_place]

theorem limit_growth (hL : 0 < L) (hr : 0 ≤ r) (hw : 0 ≤ w) (m : ℕ) (a : Site L) :
    Tendsto (fun n : ℕ => growth (cubicMesh L (m+1) (n+1) r 0 w) a)
      atTop (𝓝 (growth (labelledThermal L r ((m+1:ℕ)*w)) a)) := by
  have hc : Continuous (fun K : LabelKernel (Site L) (L^3) => traceOf K (probe a)) := by
    unfold traceOf
    refine Continuous.div_const (continuous_finsetSum _ fun x _ =>
      continuous_finsetSum _ fun σ _ => ?_) _
    exact (continuous_id.matrix_elem x (x ∘ σ)).mul continuous_const
  have ht := hc.continuousAt.tendsto.comp (cubicMesh_limit hL (m+1) r 0 w)
  have hu := ht.div (mesh_partition hL (m+1) r 0 w) (Z_pos L hr (by positivity)).ne'
  unfold growth symTrace
  rw [partition_trace]
  exact hu.comp (tendsto_add_atTop_nat 1)

theorem bound_growth [NeZero L] (hL : 3 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ 1) (ha : RateOK r w)
    (hw : 512 ≤ w) (hs : sized L m ((m+1:ℕ)*w) ε) (a : Site L) :
    growth (labelledThermal L r ((m+1:ℕ)*w)) a ≤ popCost (compareCost m ((m+1:ℕ)*w)) := by
  have hK : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  refine le_of_tendsto (limit_growth (by omega) hr (by linarith : 0 ≤ w) m a)
    (Eventually.of_forall fun n => ?_)
  have H : Dilute (cubicGraph L) (L^3) n m (cubicRates L r) (w/((n+1:ℕ):ℝ)) :=
    cubic_dilute_of_rate hL hr ha hw
  obtain ⟨h,hh,hz⟩ := H.center hK
  have P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) := by
    refine ⟨(site_card L).symm,div_pos (by linarith) (by positivity),?_,by norm_num,
      cubic_positive hr,traffic_diag (by omega) _,fun x => ?_⟩
    · rw [Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
      exact le_trans (by linarith : (1:ℝ) ≤ w)
        (le_mul_of_one_le_right (by linarith) (by exact_mod_cast Nat.succ_pos m))
    exact (cubicRates_sum hr x).trans (mul_le_of_le_one_right (by norm_num) hr')
  rw [measure_growth P]
  exact exp_site P H hh hz le_rfl hs a

theorem uniform_growth {v g : ℝ} (hv : 1 ≤ v) (hg : 10^19 ≤ g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      ∀ a : Site L, growth (labelledThermal L g⁻¹ (v*g)) a ≤ C := by
  have hp : 0 < g := by linarith
  have ht : 4608 ≤ v*g := le_trans (by linarith : 4608 ≤ g) (le_mul_of_one_le_left hp.le hv)
  obtain ⟨m,w,hw,hu,he⟩ := Sweep.fixed_layers ht
  have ha : RateOK g⁻¹ w :=
    Or.inr ⟨hu,(inv_anti₀ (by positivity) hg).trans Sweep.clipped_radius⟩
  rw [he]
  refine ⟨popCost (compareCost m (((m+1:ℕ):ℝ)*w)),?_,?_⟩
  · exact add_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (compareCost_pos _ _))
  filter_upwards [eventually_ge_atTop 3,
    sized_tail m (((m+1:ℕ):ℝ)*w) zero_lt_one] with L hl hs
  let : NeZero L := ⟨by omega⟩
  exact bound_growth hl (inv_pos.mpr hp).le (inv_le_one_of_one_le₀ (by linarith)) ha hw hs

end Mott.Tags
