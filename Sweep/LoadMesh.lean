module

public import Sweep.LoadDelete
public import Sweep.ParcelShift

/-! # Canonical counting measures at the origin of a film -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {S : Type} [Fintype S] [DecidableEq S] {p n m K k N : ℕ}
  {B : Matrix S S ℝ} {t h w β ε : ℝ}
  [NeZero K] {G : Vicinity S}


theorem initial_marked (hn : N = Fintype.card S) (hp : N ≤ K)
    (hs : Supported G B) (hd : ∀ x, B x x = 0)
    (n m : ℕ) (h w : ℝ) (f : (S → ℕ) → ℝ) :
    slotTest (mesh N (m+1) (n+1) h w B) (fun v _ => f v) /
      symTrace (mesh N (m+1) (n+1) h w B) =
      (catalog G K n m).marked (closedW B h (w/((n+1:ℕ):ℝ))) excess 0
        (fun A => f (loads A 0 0)) := by
  subst N
  rw [reel_trace hp,Catalogue.marked,← sector_coeff hs hd,sector_board,boardSum_eq,
    filmSum_glue hp]
  apply congrArg (· / _)
  have he := film_gas (h := h) (t := w/((n+1:ℕ):ℝ)) hs hd univ
    (fun (A : Finset (Film S K n m)) j => flag (j = 0) * f (loads A 0 0))
  simp only [subset_univ,ite_true] at he
  unfold Catalogue.charge
  rw [← he]
  refine sum_congr rfl fun z _ => ?_
  rw [Weighted.const_eval _ (spool_total hp z),canonW,excess_zero]
  by_cases hx : closedW B h (w/((n+1:ℕ):ℝ)) z = 0
  · simp only [hx,zero_mul,ite_self]
  rw [loads_pieces (film_routed hs hx)]
  simp only [flag,mul_ite,ite_mul,one_mul,mul_zero,zero_mul]
  rfl

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε b : ℝ}
  {x y : Site L}

variable (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) b (w/((n+1:ℕ):ℝ)))


theorem initial_law [NeZero K] (hp : L^3 ≤ K) (h : ℝ) (f : (Site L → ℕ) → ℝ) :
    P.law.eval (fun q => f q.1.val) =
      (catalog (cubicGraph L) K n m).marked (closedW (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
        excess 0 (fun A => f (loads A 0 0)) := by
  rw [← initial_marked (B := cubicRates L r) P.filling hp (supported_traffic (fun _ => r)) P.diag n m h w f,
    MeshLaw.law,Weighted.unit_eval,tips_total _ ((slice_anonymous _ _ _ _).pow _)]
  simp only [Weighted.eval,tips,Fintype.sum_prod_type,slotTest,pow_mul]
  have he : mesh (L^3) (m+1) (n+1) b w (cubicRates L r) =
      mesh (L^3) (m+1) (n+1) h w (cubicRates L r) :=
    (mesh_same _ _ _ _ _ _).symm.trans (mesh_same _ _ _ _ _ _)
  rw [← he]
  rfl

end Mott.Tags
