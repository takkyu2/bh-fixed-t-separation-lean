module

public import Sweep.LiveBalance

/-! # Uniform control on all exceptional wirings, including empty surviving sets -/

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

open Spray

variable (S : Spray α)

theorem bound_solution {X : Type} [Fintype X] {A : Matrix X X ℝ}
    {u v : X → ℝ} (ht : Tilt A (1-r) v u) (ha : Markov A)
    (hr : 0 < r) (hu : r ≤ 1) (hv : ∀ x, |v x| ≤ 1) (x : X) :
    |u x| ≤ 1/r := by
  obtain ⟨y,_,hy⟩ := univ.exists_max_image (fun z => |u z|) ⟨x,mem_univ _⟩
  have hb : |(A *ᵥ u) y| ≤ |u y| := by
    rw [mulVec,dotProduct]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have he (z) : |A y z * u z| ≤ A y z * |u y| := by
      rw [abs_mul,abs_of_nonneg (ha.1 _ _)]
      exact mul_le_mul_of_nonneg_left (hy z (mem_univ z)) (ha.1 _ _)
    exact (sum_le_sum fun z _ => he z).trans_eq (by rw [← sum_mul,ha.2.1,one_mul])
  refine (hy x (mem_univ x)).trans ((le_div_iff₀ hr).mpr ?_)
  have hh := (congrArg abs (ht y)).le.trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)] at hh
  linarith only [hh,hv y,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu)]

theorem bias_bound (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1) (hq : ∀ z, |q z| ≤ 1)
    (hz : z ∈ B) :
    |biasIn D S B q z| ≤ 1/r + 1 := by
  have ht : |leaving D S B q z| ≤ 1/r :=
    bound_solution (leaving_tilt D S hs hb hc hr q) (live_markov D hb hc).flip hp hu
      (fun x => hq x) ⟨z,hz⟩
  have he := leaving_eq D S (portion_pos D S hs hc) q hz
  rw [show biasIn D S B q z = leaving D S B q z - q z by linarith only [he]]
  exact (abs_sub _ _).trans (add_le_add ht (hq z))

theorem energy_worst (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1) (hq : ∀ z, |q z| ≤ 1) :
    kernelEnergy D S B q ≤ #B * (2 * (1/r + 1) + 1) := by
  rw [kernelEnergy,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z hz => add_le_add ?_ ?_
  · have ht := mul_le_mul (hq z) (bias_bound D S hs hb hc hr hp hu hq hz)
      (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at ht
    linarith only [(le_abs_self _).trans ht]
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hq z) 2

end Mott.Wind.Resolvent
