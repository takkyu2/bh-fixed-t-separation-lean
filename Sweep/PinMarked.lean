module

public import Sweep.PinLaw

/-! # The local marked variable has the same canonical normalization in each sector -/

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


variable [NeZero K]

theorem test_marked {j p : ℕ} (hr : L^3 = j+p) (hp : L^3 ≤ K) (h : ℝ)
    (π : Equiv.Perm (Config (Site L) j)) (c : Config (Site L) j → ℝ)
    (n m : ℕ) (w r : ℝ) (hd : ∀ x, cubicRates L r x x = 0) :
    (field j ((m+1:ℕ)*w) h *
      ∑ z : Film (Site L) K n m, pinned (period K n m (cubicRates L r) h (w / (n+1:ℕ))) p z *
        visit (excursion j (cubicRates L r) (w / (n+1:ℕ)) z) π c) /
      symTrace (mesh (L^3) (m+1) (n+1) h w (cubicRates L r)) =
    field j ((m+1:ℕ)*w) h *
      (catalog (cubicGraph L) K n m).marked (closedW (cubicRates L r) h (w / (n+1:ℕ))) excess
        (-(j:ℤ)) (tested j (cubicRates L r) (w / (n+1:ℕ)) π c) := by
  have hs : Supported (cubicGraph L) (cubicRates L r) := supported_traffic (fun _ => r)
  have hs' := (site_card L).trans hr
  have hb := (site_card L).le.trans hp
  rw [test_gas hs' hs hd,marked,← sector_coeff hs hd,sector_board,boardSum_eq,
    filmSum_glue hb,site_card,mul_div_assoc]

def chosen (k : ℕ) : LocalStat := fun _ q x => oneMark x k (place q.1) q.2
def distinctAt (x y : Site L) (k : ℕ) (q : Tip (Site L) (L^3)) :=
  twoMarks x y k (place q.1) q.2

theorem chosen_law (x : Site L) (hk : k+1 ≤ L^3) (hp : L^3 ≤ K) (h : ℝ) :
    P.law.eval (fun q => chosen (k+1) L q x) =
    field (k+1) ((m+1:ℕ)*w) h *
      (catalog (cubicGraph L) K n m).marked (closedW (cubicRates L r) h (w / (n+1:ℕ))) excess
        (-((k+1:ℕ):ℤ)) (rootedWeight x k r (w / (n+1:ℕ))) := by
  let p := L^3 - (k+1)
  have hr : L^3 = k+1+p := by unfold p; omega
  unfold chosen
  rw [law_trace P h (inv_oneMark x (k+1)),oneMark_trace,spot_eq x hr (show p ≤ K by omega),
    test_marked hr hp h _ _ _ _ _ _ P.diag,root_test]

theorem distinct_law (x y : Site L) (hk : k+1+(k+1) ≤ L^3) (hp : L^3 ≤ K) (h : ℝ) :
    P.law.eval (distinctAt x y (k+1)) =
    field (k+1+(k+1)) ((m+1:ℕ)*w) h *
      (catalog (cubicGraph L) K n m).marked (closedW (cubicRates L r) h (w / (n+1:ℕ))) excess
        (-((k+1+(k+1):ℕ):ℤ)) (rootedTwin x y k r (w / (n+1:ℕ))) := by
  let p := L^3 - (k+1+(k+1))
  have hr : L^3 = k+1+(k+1)+p := by unfold p; omega
  unfold distinctAt
  rw [law_trace P h (inv_twoMarks x y (k+1)),twoMarks_trace,
    spots_eq x y hr (show p ≤ K by omega),test_marked hr hp h _ _ _ _ _ _ P.diag]
  rfl

end Mott.Tags
