module

public import Sweep.Activity
public import Winding.Total
public import Mott.History

/-! # The projected population moment under the canonical history law -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


variable [NeZero K] (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))

theorem history_eval (f : Finset (Film (Site L) K n m) → ℝ) :
    (fixedLaw K n m p h P.rate P.positive.le).eval (fun z => f (pieces (cubicGraph L) z)) =
      (particles L K n m).massOn (localRate r w h) univ
        (fun A => f A * flag (Catalogue.charge excess A = 0)) := by
  have he := film_gas (K := K) (h := h) (t := w/((n+1:ℕ):ℝ))
    (supported_traffic _) P.diag univ (fun A e => f A * flag (e = 0))
  simp only [subset_univ,ite_true] at he
  rw [fixed_eval]
  refine Eq.trans ?_ he
  refine sum_congr rfl fun z _ => ?_
  rw [canonW,flag,excess_zero,← P.filling]
  split <;> simp [cubicRates]

theorem history_marker (hp : p ≤ K) (H : Thin L r w h)
    {d : Film (Site L) K n m → ℝ}
    (hf : ∀ y, fee space (fun z => localRate r w h z * Real.exp (d z))
      ((particles L K n m).objects univ) y ≤ 1/2)
    (hq : ∀ q, sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) q ≤
      Catalogue.comparison * sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) 0)
    (x : Site L) :
    (P.histories K).eval (fun z => marker space d x (pieces (cubicGraph L) z)) ≤
      Catalogue.comparison * Real.exp (1/2) := by
  rw [MeshLaw.histories,Weighted.unit_eval,div_le_iff₀ (P.histories_pos hp),
    history_eval P, P.histories_sector, sector_coeff (B := cubicRates L r) (supported_traffic _) P.diag]
  apply canonical_moment _ _ _ (H.nonneg) Catalogue.comparison_pos.le
  · intro q
    have e := hq q
    rw [sector_coeff (B := cubicRates L r) (supported_traffic _) P.diag,
      sector_coeff (B := cubicRates L r) (supported_traffic _) P.diag] at e
    exact e
  · exact hf

end Mott.Short
