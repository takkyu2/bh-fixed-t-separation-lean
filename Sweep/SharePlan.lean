module

public import Sweep.SharePair

/-! # The finite covariance bound for a physical charge field on the switch network -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512


open Sweep.Chain TestSet Spray Mott.Wind.Scale
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
variable {L Q J N m t n k F H : ℕ} {η r W δ Z A f X Y R κ Λ : ℝ}
variable [NeZero L] {u : Cutoffs} {s : α → Site L} {q₃ : Axis → α → ℝ}


variable {p : PairSettings} {V G B C : ℝ}


omit [NeZero L] in
theorem compared_opening (D : Switches ι α)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * coverRisk D η s Q m F) 0) :
    Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * openingRisk D η s Q m F) 0 :=
  ⟨mul_nonneg (by positivity) (openingRisk_nn _ _ _ _ _ _),
    (mul_le_mul_of_nonneg_left (opening_le_cover D η s Q m F) (by positivity)).trans ho.2⟩

theorem shared_probes (D : Switches ι α) (hb : D.Built) (hf : Embedded D s q₃)
    (hq : Crowded s Q) (h : Adequate u L Q m F η)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * openingRisk D η s Q m F) 0)
    (j : Axis) (c : Toss ι) (hr : η ≤ r) (hp : 0 < r) (hu : r ≤ 1/2) :
    probesMean D (uniformPins α hp hu) (q₃ j) ≤
      sharedCost L u.W ((flow (q₃ j) univ ^ 2)^2) (baseMass s q₃ (D.run c) ^ 2) :=
  first_shared _ (Weighted.paired_total _ (Coins.total _) (total _)) _
    (probes_shared D hb hf hq h ho j c hr hp hu)

theorem shared_pair (D : Switches ι α) (hb : D.Built) (hf : Embedded D s q₃)
    (hq : Crowded s Q) (h : Adequate u L Q m F η) (hp : p.Fits L Q)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * coverRisk D η s Q m F) 0)
    (hr : η ≤ r) (hr' : r ≤ 1/2) (hk : r ≤ κ) (hk' : κ ≤ 1/2)
    (hn : η ≤ 1/(2*p.n)) (j : Axis) (c : Toss ι) :
    let G := (flow (q₃ j) univ ^ 2)^2
    let Y := baseMass s q₃ (D.run c) ^ 2
    |covariance D (uniformPins α (h.density.trans_le hr) hr') (q₃ j)| ≤
      pairBill p α m r (sharedCost L u.W G Y) (fourthCost L u.W G Y)
        (roundRisk D η κ s Q m F p.k p.R p.δ) := by
  intro G Y
  have ho' := compared_opening D ho
  refine reduced_pair D hb hp (h.density.trans_le hr) hr' hk hk' h.density hr
    (fun x => (hf.2 j c x).1) s m F ?_ ?_ ?_ ?_
  · exact shared_probes D hb hf hq h ho' j c hr _ hr'
  · exact probes_shared D hb hf hq h ho' j c hr _ hr'
  · exact first_shared _ (fair ι).total _ (moment_plan D hb hf hq h ho' j c)
  exact shared_probes D hb hf hq h ho' j c hn _ (pair_retention hp)

end Mott.Wind.Resolvent
