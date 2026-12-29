module

public import Sweep.LiveIsolate

/-! # Vanishing winding and bounded arc energy of the small components -/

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

variable {p : α → ℝ}

theorem gauge_trace (hs : Covers D S) (hc : mesh (D.run c) P = C)
    (he : ExactPart D C q p) :
    kernelTrace D S C q = 0 := by
  apply (mul_eq_zero.mp _).resolve_left (portion_pos D S hs hc).ne'
  rw [integrated_trace D S hs]
  simp only [exact_lost D he,Weighted.eval_const,zero_mul]

omit [Fintype ι] in
theorem gauge_route (hc : mesh (D.run c) P = C) (he : ExactPart D C q p) :
    Route D C c q (fun z => -p z) := by
  intro u _
  have ht := rotate hc (fun z => p z * u z)
  rw [sum_congr rfl fun z hz => (show q z * u (D.run c z) = (p (D.run c z) - p z) * u (D.run c z)
      from congrArg (· * u (D.run c z)) (he c z hz ((closed hc z).mpr hz)))]
  simp only [sub_mul,neg_mul,mul_sub,sum_sub_distrib,sum_neg_distrib,ht]
  ring

theorem gauge_bound (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = C)
    (he : ExactPart D C q p) (ht : ∀ z ∈ C, |p z| ≤ Q) (hq : ∀ z, |q z| ≤ 1) :
    kernelEnergy D S C q ≤ #C * (4 + 10 * (Q:ℝ)^2) := by
  refine (route_bound D S hs hb hc (gauge_route D hc he)).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z hz => ?_
  rw [neg_sq]
  have hu := pow_le_pow_left₀ (abs_nonneg _) (ht z hz) 2
  have hv := pow_le_pow_left₀ (abs_nonneg _) (hq z) 2
  rw [sq_abs] at hu hv
  linarith only [hu,hv]

end Mott.Wind.Resolvent
