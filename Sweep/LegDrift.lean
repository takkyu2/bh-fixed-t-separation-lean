module

public import Sweep.LegDefect

/-! # Prefix stationarity with prescribed endpoint scores -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {F : ι → Ticket S}
  {n a c : ℕ} {H δ r : ℝ} {D : Ticket S}


variable {A : S → S → ℝ} {x y : Fin p}

namespace MeshLaw
variable (P : MeshLaw p J B h t)

theorem sensor_drift (hA : ∀ z w, |A z w| ≤ 1) (x y : Fin p) {N : Wiring p → ℝ} (hN : ∀ σ, N σ ∈ Set.Icc (0:ℝ) 1) (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region)
    (hx : ∀ i, (F i).Reach B r a) (hr : 0 < r) (hc : 0 < c) (hs : c*t*r ≤ 1)
    (hu : a*c ≤ J) (ht : ∀ i, t*(↑(a*c):ℝ)*(F i).region.card ≤ 1)
    (hH : Real.exp 6 / (c*t*r)^(2*a) ≤ H) (R S₀ : Finset (Fin p)) (n : ℕ)
    (hd : 0 ≤ δ)
    (h₁ : Operations.cost H 1 0 ≤ δ^2 * Fintype.card ι)
    (h₂ : 1*((hopCost+1)*t*(↑(a*c):ℝ)*p) ≤ δ*Fintype.card ι) :
    |P.law.eval (fun q => ∑ i, sensor A x y q * ((F i).watch R S₀ n q * (F i).change N q))| ≤ 2*δ*Fintype.card ι := by
  let Q := P.strip (a*c)
  have hw := Ticket.exclusive F R S₀ n
  have op := Ticket.operations (D := F) ha hx P.rate P.diag P.positive P.offset hr ht
    (P.pos (J-a*c)) ((slice_anonymous _ _ _ _).pow _) hc hs hH
  have hf := op.orthogonal_drift hw (P.strip_mass hu) (Ticket.monitor_le hN hA x y)
      (show 0 ≤ δ/2 by positivity) (by linarith only [h₁])
  have hl : Q.eval (fun z => 1*∑ i, (F i).loss t z) ≤ δ*Fintype.card ι := by
    rw [Q.eval_mul]
    exact (mul_le_mul_of_nonneg_left (P.spent (F := fun i => (F i).toParcel) ha hu) hw.positive).trans h₂

  have hl' : Q.eval (fun z => 1*(∑ i, (F i).loss t z) + 2) ≤ δ*Fintype.card ι + 2 := by
    rw [Q.eval_add,Q.const_eval (P.strip_mass hu)]
    exact add_le_add hl le_rfl
  rw [← P.strip_eval hu]
  refine le_trans ?_ (show δ/2 * Fintype.card ι + (δ * Fintype.card ι + 2) ≤
    2*δ*Fintype.card ι by linarith only [sensor_slack P.positive hr hc hs hH hd h₁])
  refine Q.transfer_abs hf hl' (fun z _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    (F i).sensor_missing B h P.positive.le hN hA x y z (hw.bound i z.1)).trans ?_)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  exact add_le_add le_rfl ((add_le_add (Ticket.few_hits ha _ x) (Ticket.few_hits ha _ y)).trans_eq
    (by norm_num))

theorem sensor_joint (hA : ∀ z w, |A z w| ≤ 1) {N : Wiring p → ℝ} (hN : ∀ σ, N σ ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region)
    (hx : ∀ i, (F i).Reach B r a) (hr : 0 < r) (hc : 0 < c) (hs : c*t*r ≤ 1)
    (hu : a*c ≤ J) (ht : ∀ i, t*(↑(a*c):ℝ)*(F i).region.card ≤ 1)
    (hH : Real.exp 6 / (c*t*r)^(2*a) ≤ H) (R : Finset (Fin p)) (x y : Fin p) (n : ℕ)
    (hd : 0 ≤ δ)
    (h₁ : Operations.cost H 1 0 ≤ δ^2 * Fintype.card ι)
    (h₂ : 1*((hopCost+1)*t*(↑(a*c):ℝ)*p) ≤ δ*Fintype.card ι) :
    |P.law.eval (fun q => ∑ i, sensor A x y q * (F i).joint R x y n N q)| ≤ 6*δ*Fintype.card ι := by
  have h (S₀) := P.sensor_drift hA x y hN ha hx hr hc hs hu ht hH R S₀ n hd h₁ h₂
  simp only [Ticket.joint_eq,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,Weighted.eval_sub,Weighted.eval_add]
  have hx := abs_le.mp (h {x})
  have hy := abs_le.mp (h {y})
  have hz := abs_le.mp (h {x,y})
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]


end MeshLaw

end Mott
