module

public import Sweep.VisitDrift

/-! # Joint visits by two specified prefixes via three first-visit estimates -/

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

def joint (D : Ticket S) (R : Finset (Fin p)) (x y : Fin p) (n : ℕ) (N : Wiring p → ℝ) (q : Tip S p) :=
  D.watch R {x} n q * D.watch R {y} n q * D.change N q

omit [DecidableEq S] in
theorem joint_eq (D : Ticket S) (R : Finset (Fin p)) (x y : Fin p) (n : ℕ) (N : Wiring p → ℝ) (q : Tip S p) :
    D.joint R x y n N q = D.watch R {x} n q * D.change N q +
      D.watch R {y} n q * D.change N q - D.watch R {x,y} n q * D.change N q := by
  rw [joint,watch,watch,Marks.both_flags,sub_mul,add_mul]; rfl

end Ticket

namespace MeshLaw
variable (P : MeshLaw p J B h t)

theorem joint_drift {N : Wiring p → ℝ} (hN : ∀ σ, N σ ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region)
    (hx : ∀ i, (F i).Reach B r a) (hr : 0 < r) (hc : 0 < c) (hs : c*t*r ≤ 1)
    (hu : a*c ≤ J) (ht : ∀ i, t*(↑(a*c):ℝ)*(F i).region.card ≤ 1)
    (hH : Real.exp 6 / (c*t*r)^(2*a) ≤ H) (R : Finset (Fin p)) (x y : Fin p) (n : ℕ)
    (hd : 0 ≤ δ)
    (h₁ : Operations.cost H 1 0 ≤ δ^2 * Fintype.card ι)
    (h₂ : 1*((hopCost+1)*t*(↑(a*c):ℝ)*p) ≤ δ*Fintype.card ι) :
    |P.law.eval (fun q => ∑ i, (F i).joint R x y n N q)| ≤ 6*δ*Fintype.card ι := by
  have h (S₀) := P.visit_drift hN ha hx hr hc hs hu ht hH R S₀ n hd h₁ h₂
  simp only [Ticket.joint_eq,sum_sub_distrib,sum_add_distrib,Weighted.eval_sub,Weighted.eval_add]
  have hx := abs_le.mp (h {x})
  have hy := abs_le.mp (h {y})
  have hz := abs_le.mp (h {x,y})
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]

end MeshLaw

end Mott
