module

public import Sweep.VisitVariance
public import Sweep.TicketDrift

/-! # Stationarity for the swaps reached from any set of sampled labels -/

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


namespace Ticket

def watch (D : Ticket S) (R X : Finset (Fin p)) (n : ℕ) (q : Tip S p) :=
  flag (Marks.Visit q.2 R X n (D.Touch q.1))

omit [DecidableEq S] in
theorem outside (D : Ticket S) (q : Tip S p) :
    Marks.Off q.2 (D.act q).2 (D.Touch q.1) := by
  intro z hz
  rw [act,Perm.mul_apply,op_same hz]

omit [DecidableEq S] [Fintype ι] in
theorem exclusive (F : ι → Ticket S) (R X : Finset (Fin p)) (n : ℕ) :
    Exclusive (fun i => (F i).act) (fun i => (F i).watch R X n) 1 := by
  constructor
  · exact zero_le_one
  · intro i z; unfold watch; rw [abs_of_nonneg (flag_nonneg _)]; exact (flag_unit _).2
  intro i j z
  exact Marks.orthogonal (P := R) (S := X) (n := n) ((F i).outside z) ((F j).outside z)

def change (D : Ticket S) (N : Wiring p → ℝ) (q : Tip S p) := N (D.act q).2 - N q.2

omit [DecidableEq S] in
theorem change_le (D : Ticket S) {N : Wiring p → ℝ} (hN : ∀ σ, N σ ∈ Set.Icc (0:ℝ) 1)
    (q : Tip S p) : |D.change N q| ≤ 1 := by
  rw [change,abs_le]
  constructor <;> linarith only [(hN q.2).1,(hN q.2).2,(hN (D.act q).2).1,(hN (D.act q).2).2]

theorem read_missing (D : Ticket S) (B : Matrix S S ℝ) (h : ℝ) (ht : 0 ≤ t)
    {N : Wiring p → ℝ} (hN : ∀ σ, N σ ∈ Set.Icc (0:ℝ) 1)
    (z : Strip S p T) {w : ℝ} (hw : |w| ≤ 1) :
    |w * D.change N z.1 - (D.gate p T B h t).take z * w * D.change N z.1| ≤
      1 * D.loss t z := by
  have he : w * D.change N z.1 = flag (D.Active z.1.1) * w * D.change N z.1 := by
    by_cases ha : D.Active z.1.1
    · rw [flag_one ha,one_mul]
    simp [change,act,op,ha]
  rw [he,← sub_mul,← sub_mul,abs_mul,abs_mul,mul_comm (1:ℝ)]
  exact (mul_le_of_le_one_right (by positivity) (D.change_le hN _)).trans
    (mul_le_mul (D.missing ht B h z) hw (abs_nonneg _) (add_nonneg (D.churn_pos z) (D.load_pos z ht)))

end Ticket

namespace MeshLaw
variable (P : MeshLaw p J B h t)

theorem visit_drift {N : Wiring p → ℝ} (hN : ∀ σ, N σ ∈ Set.Icc (0:ℝ) 1) (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region)
    (hx : ∀ i, (F i).Reach B r a) (hr : 0 < r) (hc : 0 < c) (hs : c*t*r ≤ 1)
    (hu : a*c ≤ J) (ht : ∀ i, t*(↑(a*c):ℝ)*(F i).region.card ≤ 1)
    (hH : Real.exp 6 / (c*t*r)^(2*a) ≤ H) (R S₀ : Finset (Fin p)) (n : ℕ)
    (hd : 0 ≤ δ)
    (h₁ : Operations.cost H 1 0 ≤ δ^2 * Fintype.card ι)
    (h₂ : 1*((hopCost+1)*t*(↑(a*c):ℝ)*p) ≤ δ*Fintype.card ι) :
    |P.law.eval (fun q => ∑ i, (F i).watch R S₀ n q * (F i).change N q)| ≤ 2*δ*Fintype.card ι := by
  let Q := P.strip (a*c)
  have hw := Ticket.exclusive F R S₀ n
  have hM (z : Tip S p) : |N z.2| ≤ 1 := by rw [abs_of_nonneg (hN _).1]; exact (hN _).2
  have op := Ticket.operations (D := F) ha hx P.rate P.diag P.positive P.offset hr ht
    (P.pos (J-a*c)) ((slice_anonymous _ _ _ _).pow _) hc hs hH
  have hf := op.orthogonal_drift hw (P.strip_mass hu) hM hd (by simpa using h₁)
  have hl : Q.eval (fun z => 1*∑ i, (F i).loss t z) ≤ δ*Fintype.card ι := by
    rw [Q.eval_mul]
    exact (mul_le_mul_of_nonneg_left (P.spent (F := fun i => (F i).toParcel) ha hu) hw.positive).trans h₂
  rw [← P.strip_eval hu,two_mul,add_mul]
  refine Q.transfer_abs hf hl (fun z _ => ?_)
  rw [← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => (F i).read_missing B h P.positive.le hN z (hw.bound i z.1))

end MeshLaw

end Mott
