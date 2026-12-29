module

public import Sweep.FoldClosed
public import Sweep.Band

/-! # Suppression of the uniform current on the fine meshes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Full
set_option synthInstance.maxSize 512


open Sweep.Current (draw oriented line)
variable {L K n : ℕ} {v g : ℝ}

theorem constant_line (w : Word L n) (i : Axis) :
    line (draw (oriented i (fun _ => 1))) w = (displacement w i : ℝ) := by
  simp only [line,displacement,Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold draw Mott.increment
  cases w j
  · simp
  simp only [Option.elim_some,oriented,mul_one]
  rfl

theorem constant_signal (hL : 3 ≤ L) (hp : L^3 ≤ K) (m : ℕ)
    (hv : 0 < v) (hg : 0 < g) (i : Axis) :
    Tendsto (fun n => meshSignal hp n m (inv_nonneg.mpr hg.le) (stepTime m hv hg) i (fun _ => 1))
      atTop (𝓝 ((L:ℝ)^2 * Sweep.total v g i L)) := by
  have ht := signal_limit hL hp m (inv_nonneg.mpr hg.le) (stepTime m hv hg) i (fun _ => 1)
  rw [mul_div_cancel₀ _ (by positivity : ((m+1:ℕ):ℝ) ≠ 0)] at ht
  rw [Sweep.total_eq v hg,W₂]
  convert ht using 2
  symm
  rw [← (exact_square hL _ _ i (fun _ => 1)).tsum_eq,← tsum_mul_left]
  congr 1
  funext n
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : mass g⁻¹ (v*g) a = 0
  · simp only [ha,zero_mul,mul_zero]
  rw [constant_line,winding_eq a ha,Int.cast_mul,Int.cast_natCast,mul_pow,mul_left_comm]

theorem constant_small (hg : Sweep.G ≤ g) (ht : 2048 ≤ 2*v/g) :
    ∀ᶠ L : ℕ in atTop, ∀ i, Sweep.total v g i L < 1 := by
  have h := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul Sweep.windCost
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop 3,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (48*(2*v/g/Mott.strength^2))), h.eventually (gt_mem_nhds zero_lt_one)]
    with L hL hl hs
  exact fun i => (Sweep.winding_decay hL hg ht le_rfl hl i).2.trans_lt hs

end Mott.Wind.Full
