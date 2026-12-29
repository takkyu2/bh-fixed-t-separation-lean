module

public import Sweep.BandGates

/-! # Exact identification of two presentations of the canonical film law -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Short Wind Wind.Full Catalogue
variable {L K n m : ℕ} [NeZero K] {r w h : ℝ}
  (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
  (H : Dilute (cubicGraph L) K n m (cubicRates L r) (w/((n+1:ℕ):ℝ)))


theorem histories_filled (f : FilmBag L K n m → ℝ) :
    (P.histories K).eval (fun z => f (pieces (cubicGraph L) z)) =
      (filled H h).eval f := by
  rw [MeshLaw.histories,Weighted.unit_eval,history_eval P f,P.histories_sector,
    sector_coeff (B := cubicRates L r) (supported_traffic _) P.diag,filled,zero_eval,marked]
  exact congrArg (fun g => (particles L K n m).massOn (localRate r w h) univ g / _)
    (funext fun A => mul_comm (f A) (flag (Catalogue.charge excess A = 0)))

include P in
theorem bond_filled (hr : 0 ≤ r) (hw : 0 ≤ w) (f : FilmBag L K n m → ℝ) :
    (bondLaw L K n m hr hw).eval (fun z => f (pieces (cubicGraph L) z)) =
      (filled H h).eval f := by
  rw [peak_transfer P hr hw,histories_filled P H]

end Mott.Spatial
