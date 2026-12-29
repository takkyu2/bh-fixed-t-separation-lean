module

public import Sweep.MomentPlan
public import Sweep.BaseFilm
public import Winding.PinWeights

/-! # Physical winding on a routed film, including arbitrary exceptional boards -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512


open Scale Sweep.Chain
variable {τ : Type} {L K p n m d Q M F : ℕ} {η : ℝ} {u : Cutoffs}

theorem rough_self {α : Type} [Fintype α] (f : Perm α) {q : α → ℝ}
    (h : ∀ x, |q x| ≤ 1) : self q f ^ 2 ≤ (Fintype.card α:ℝ)^4 := by
  rw [show 4 = 2*2 by rfl,pow_mul]
  refine pow_le_pow_left₀ (self_nonneg _ _) ?_ _
  have hh := Probe.participant_sum f (fun _ _ => (Fintype.card α:ℝ))
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  rw [self,sq]
  rw [← hh]
  refine sum_le_sum fun A _ => ?_
  have ha : |∑ x ∈ A, q x| ≤ #A := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s := A) fun x _ => h x
  rw [cost,sq,sum_const,nsmul_eq_mul]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ha (ha.trans (Nat.cast_le.mpr (card_le_univ A))) (abs_nonneg _) (by positivity))

variable [NeZero L] [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  (B : Book τ L K n m p d) {π : Reel p n m}

def boardMoment (π : Reel p n m) (i : Axis) :=
  ((L:ℝ)^2)^2 * (fair B.Mark).law.eval (fun c =>
    self (filmD B.slots (seam i) B.z) ((B.contacts.circuit π).run c) ^ 2)

omit [NeZero L] in
theorem reduced_moment (hf : B.chart.Follows π) (i : Axis) :
    boardMoment B π i = (fair B.Mark).law.eval (fun c =>
      self (currents (disp B) (activeFilm B) i) ((smallCircuit B π).run c) ^ 2) := by
  rw [boardMoment,← Weighted.eval_mul]
  refine Weighted.eval_congr _ fun c _ => ?_
  change _ = self (datum (activeFilm B) (disp B i))
    (reduced ((B.contacts.circuit π).run c) (activeFilm B)) ^ 2
  rw [reduced_self _ (off_disp B i),Contacts.circuit_run,self_disp B (B.contacts.change_follows c hf),
    mul_pow]

omit [NeZero L] in
theorem rough_board (hf : B.chart.Follows π) (i : Axis) :
    boardMoment B π i ≤ (#(activeFilm B):ℝ)^4 := by
  rw [reduced_moment B hf]
  refine Weighted.eval_upper _ (fair _).total fun c _ => ?_
  simpa only [Fintype.card_coe] using
    rough_self ((smallCircuit B π).run c) (q := currents (disp B) (activeFilm B) i)
      (fun z => ((active_embedding B hf).2 i c z).1)

theorem board_moment (hf : B.chart.Follows π) (i : Axis)
    (hq : Crowded (place B.chart.site (activeFilm B)) Q) (h : Adequate u L Q M F η)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 *
      openingRisk (smallCircuit B π) η (place B.chart.site (activeFilm B)) Q M F) 0) :
    boardMoment B π i ≤ fourthCost L u.W ((bondSum B.slots B.z i (fun _ => 1)^2)^2)
      (bondMass B.slots B.z ^ 2) := by
  have ha := moment_plan (smallCircuit B π)
    (compressed_built (B.contacts.circuit π) (B.contacts.built _) (active_contacts B π))
    (active_embedding B hf) hq h ho i (fun _ => false)
  rw [bond_const,bond_mass B hf] at ha
  rw [reduced_moment B hf]
  exact ha

end Mott.Wind.Resolvent
