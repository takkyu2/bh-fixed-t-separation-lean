module

public import Sweep.TicketGate

/-! # Missing paths and the drift of the long-cycle count with arbitrary initial occupations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {F : ι → Ticket S} {W : ι → Tip S p → ℝ}
  {k m a c : ℕ} {K H δ r : ℝ} {D : Ticket S}

namespace Ticket

theorem missing (D : Ticket S) (ht : 0 ≤ t) (B : Matrix S S ℝ) (h : ℝ)
    (z : Strip S p T) :
    |flag (D.Active z.1.1) - (D.gate p T B h t).take z| ≤ D.loss t z := by
  have hl := D.load_pos z ht
  have hc := D.churn_pos z
  simp only [gate,Device.take,Parcel.loss]
  by_cases ha : D.Active z.1.1
  · rw [flag_one ha]
    by_cases he : D.Quiet z ∧ D.load t z ≤ 1
    · rw [flag_one ⟨ha,he⟩,sub_self,abs_zero]; exact add_nonneg hc hl
    rw [flag_zero (fun hh => he hh.2),sub_zero,abs_one]
    exact le_of_not_gt fun hn => he ⟨Parcel.quiet_of_churn (by linarith),by linarith⟩
  rw [flag_zero ha,flag_zero (fun hh => ha hh.1),sub_self,abs_zero]
  exact add_nonneg hc hl

def delta (D : Ticket S) (k : ℕ) (q : Tip S p) :=
  numberLong k (D.act q).2 - numberLong k q.2

omit [DecidableEq S] in
theorem delta_zero {q : Tip S p} (hn : ¬D.Active q.1) (k : ℕ) :
    D.delta k q = 0 := by simp [delta,act,op,hn]

omit [DecidableEq S] in
theorem delta_le (D : Ticket S) (k : ℕ) (q : Tip S p) :
    |D.delta k q| ≤ 1 := by
  by_cases ha : D.Active q.1
  · simp only [delta,act,op,ite_eq_left ha]
    exact (exchange_flip _ _ _).count_range ha.ne k
  rw [delta_zero ha k,abs_zero]; exact zero_le_one

theorem delta_missing (D : Ticket S) (B : Matrix S S ℝ) (h : ℝ) (ht : 0 ≤ t)
    (k : ℕ) (z : Strip S p T) {w : ℝ} (hw : |w| ≤ K) :
    |w * D.delta k z.1 - (D.gate p T B h t).take z * w * D.delta k z.1| ≤
      K * D.loss t z := by
  have he : w * D.delta k z.1 = flag (D.Active z.1.1) * w * D.delta k z.1 := by
    by_cases ha : D.Active z.1.1
    · rw [flag_one ha,one_mul]
    rw [delta_zero ha k,mul_zero,mul_zero]
  rw [he,← sub_mul,← sub_mul,abs_mul,abs_mul,mul_comm K]
  exact (mul_le_of_le_one_right (by positivity) (D.delta_le _ _)).trans
    (mul_le_mul (D.missing ht B h z) hw (abs_nonneg _) (add_nonneg (D.churn_pos z) (D.load_pos z ht)))

end Ticket

namespace MeshLaw
variable (P : MeshLaw p J B h t)

theorem ticket_drift (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region)
    (hx : ∀ i, (F i).Reach B r a) (hr : 0 < r) (hc : 0 < c) (hs : c*t*r ≤ 1)
    (hu : a*c ≤ J) (ht : ∀ i, t*(↑(a*c):ℝ)*(F i).region.card ≤ 1)
    (hH : Real.exp 6 / (c*t*r)^(2*a) ≤ H) (hw : Sway (fun i => (F i).act) W K m)
    (hk : 0 < k) (hd : 0 ≤ δ)
    (h₁ : ((p:ℝ) / k)^2 * Operations.cost H K m ≤ δ^2 * Fintype.card ι)
    (h₂ : K*((hopCost+1)*t*(↑(a*c):ℝ)*p) ≤ δ*Fintype.card ι) :
    |P.law.eval (fun q => ∑ i, W i q * (F i).delta k q)| ≤ 2*δ*Fintype.card ι := by
  let Q := P.strip (a*c)
  let N := fun q : Tip S p => numberLong k q.2
  have hN (q : Tip S p) : |N q| ≤ (p:ℝ)/k := by
    rw [abs_of_nonneg (numberLong_nonneg _ _),le_div_iff₀ (by positivity),mul_comm]
    exact numberLong_le _ _
  have op := Ticket.operations (D := F) ha hx P.rate P.diag P.positive P.offset hr ht
    (P.pos (J-a*c)) ((slice_anonymous _ _ _ _).pow _) hc hs hH
  have hf := op.drift hw (P.strip_mass hu) hN hd h₁
  have hl : Q.eval (fun z => K*∑ i, (F i).loss t z) ≤ δ*Fintype.card ι := by
    rw [Q.eval_mul]
    exact (mul_le_mul_of_nonneg_left (P.spent (F := fun i => (F i).toParcel) ha hu) hw.positive).trans h₂
  rw [← P.strip_eval hu,two_mul,add_mul]
  refine Q.transfer_abs hf hl (fun z _ => ?_)
  rw [← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => (F i).delta_missing B h P.positive.le k z (hw.bound i z.1))

end MeshLaw
end Mott
