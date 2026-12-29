module

public import Sweep.PinGas
public import Sweep.LoadSteady

/-! # Position-resolved factorial moments in the closing permutation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε b : ℝ}
  {x y : Site L}

variable (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) b (w/((n+1:ℕ):ℝ)))


open Sweep.Loops Profile

def oneMark (x : Site L) (k : ℕ) : Observable L K := fun a σ =>
  ∑ i, if (orbit σ i).card = k then atSite x i a else 0

def twoMarks (x y : Site L) (k : ℕ) : Observable L K := fun a σ =>
  ∑ i, if (orbit σ i).card = k then
    (∑ j, if (orbit σ j).card = k then
      (if σ.SameCycle i j then 0 else atSites x y i j a) else 0) else 0

theorem inv_oneMark (x : Site L) (k : ℕ) : invariant (oneMark (K := K) x k) := by
  intro a τ σ
  unfold oneMark
  conv_rhs => rw [← Equiv.sum_comp τ]
  simp only [Marked.orbit_conj,atSite,Function.comp_apply]

theorem inv_twoMarks (x y : Site L) (k : ℕ) : invariant (twoMarks (K := K) x y k) := by
  intro a τ σ
  unfold twoMarks
  conv_rhs => rw [← Equiv.sum_comp τ]
  refine sum_congr rfl fun i _ => ?_
  rw [Marked.orbit_conj]
  split
  · conv_rhs => rw [← Equiv.sum_comp τ]
    simp [Marked.orbit_conj,atSites,atSite,Perm.sameCycle_conj]
  rfl

theorem length_card (σ : Wiring K) (j : Fin K) : span σ j = (orbit σ j).card :=
  Fintype.card_subtype (fun x => σ.SameCycle j x)

theorem oneMark_trace (x : Site L) (k : ℕ) (H : LabelKernel (Site L) K) :
    traceOf H (oneMark x k) = spot x H k := by
  rw [traceOf,spot,sum_comm]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  simp only [oneMark,oneRoot,length_card,view,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem twoMarks_trace (x y : Site L) (k : ℕ) (H : LabelKernel (Site L) K) :
    traceOf H (twoMarks x y k) = spots x y H k := by
  rw [traceOf,spots,sum_comm]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  simp only [twoMarks,twoRoots,oneRoot,length_card,view,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : (orbit σ i).card = k
  · simp only [hi,ite_true]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp [hi]

theorem law_trace (h : ℝ) {f : Observable L (L^3)} (hf : invariant f) :
    P.law.eval (fun q => f (place q.1) q.2) =
    traceOf (mesh (L^3) (m+1) (n+1) h w (cubicRates L r)) f /
      symTrace (mesh (L^3) (m+1) (n+1) h w (cubicRates L r)) := by
  have he : mesh (L^3) (m+1) (n+1) b w (cubicRates L r) =
      mesh (L^3) (m+1) (n+1) h w (cubicRates L r) :=
    (mesh_same _ _ _ _ _ _).symm.trans (mesh_same _ _ _ _ _ _)
  rw [← he,MeshLaw.law,Weighted.unit_eval,tips_total _ ((slice_anonymous _ _ _ _).pow _),
    mesh,← pow_mul,hf.trace ((slice_anonymous _ _ _ _).pow _)]
  simp only [Weighted.eval,tips,Fintype.sum_prod_type]

end Mott.Tags
