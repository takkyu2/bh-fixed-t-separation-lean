module

public import Sweep.ThermalLimit

/-! # The normalized response of every fixed length is a vanishing grid derivative -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


theorem marked_axis (h f : Fin L → ℝ) (i : Axis) :
    (∑ k : Site L, (∏ j, h (k j)) * f (k i)) =
      (∑ a, h a * f a) * (∑ a, h a)^2 := by
  let H := fun (j : Axis) (a : Fin L) => h a * if i = j then f a else 1
  have he (k : Site L) : (∏ j, H j (k j)) = (∏ j, h (k j)) * f (k i) := by
    unfold H
    rw [prod_mul_distrib]
    simp
  simp_rw [← he]
  rw [← Fintype.prod_sum (κ := fun _ => Fin L) H,
      ← mul_prod_erase _ (fun j => ∑ a, H j a) (mem_univ i)]
  congr 1
  · simp [H]
  calc
    _ = ∏ _j ∈ univ.erase i, ∑ a, h a := prod_congr rfl fun j hj => by
      simp [H,(mem_erase.mp hj).1.symm]
    _ = _ := by simp [card_erase_of_mem,Axis]

def responseLine (t x : ℝ) :=
  heatLine t x * (2 * Real.cos x - 4*t*Real.sin x^2)

theorem primitive (t x : ℝ) :
    HasDerivAt (fun z => 2 * Real.sin z * heatLine t z) (responseLine t x) x := by
  have hb := ((Real.hasDerivAt_cos x).const_sub 1).const_mul 2
  have he := (((Real.hasDerivAt_sin x).const_mul 2).mul ((hb.const_mul (-t)).exp))
  unfold responseLine heatLine bandEnergy
  convert he using 1
  ring

theorem fixed_response (v : ℝ) (i : Axis) (j : ℕ) :
    Tendsto (fun L => cycleResponse L v i j / ((L^3:ℕ):ℝ)) atTop (𝓝 0) := by
  let t := v * ((j:ℝ)+1)
  have hc : Continuous (responseLine t) := by
    unfold responseLine heatLine bandEnergy
    fun_prop
  have hd := (grid_derivative (primitive t) hc).mul ((grid_limit t).pow 2)
  simp only [Real.sin_two_pi,Real.sin_zero,mul_zero,zero_mul,sub_zero,zero_div] at hd
  apply hd.congr
  intro L
  simp only [cycleResponse,currentMode,mode_product]
  have he := marked_axis (L := L) (fun a => heatLine t (angle a))
    (fun a => 2*Real.cos (angle a) - 4*t*Real.sin (angle a)^2) i
  rw [show 4*((j:ℝ)+1)*v = 4*t by unfold t; ring,he,Nat.cast_pow]
  unfold responseLine peak
  rw [div_pow,div_mul_div_comm,← pow_succ']


end Bose
end Sweep
