module

public import Sweep.LaceBlend
public import Sweep.SharePlan

/-! # Uniform mark densities and fourth moment estimates for the common-cycle test -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Lace
set_option synthInstance.maxSize 512

open Sweep.Chain TestSet Spray Mott.Wind.Scale
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
variable {L Q J N m t n k F H : ℕ} {η r W δ Z A f X Y R κ Λ : ℝ}
variable [NeZero L] {u : Cutoffs} {s : α → Site L} {q₃ : Axis → α → ℝ}


variable {p : PairSettings} {V G B C : ℝ}


variable {l q : α → ℝ} {d : ℕ}

def cost (p : PairSettings) (α : Type) [Fintype α] (m : ℕ) (δ r X Y Φ : ℝ) :=
  budget p α m δ r X Y
    (earlyBudget (Fintype.card α) p.n r p.γ X Y) (16*r^2*(p.n:ℝ)^3 * X) Φ

omit [NeZero L] in
theorem cost_le (hp : p.Fits L Q) (hr : 0 ≤ r) (hl : 0 ≤ δ) (m : ℕ) (Φ : ℝ)
    {a b t w : ℝ} (ha : a ≤ X) (hb : b ≤ Y) (ht : t ≤ X) (hw : w ≤ X)
    (hd : A ≤ earlyBudget (Fintype.card α) p.n r p.γ t b)
    (he : B ≤ 16*r^2*(p.n:ℝ)^3 * w) :
    budget p α m δ r a b A B Φ ≤ cost p α m δ r X Y Φ := by
  have h₁ := hp.coarse
  have h₂ := hp.ratio
  have h₃ := hp.loss
  have h₄ := hp.floor
  have h₅ := hp.error_nn α m
  have hd' : A ≤ earlyBudget (Fintype.card α) p.n r p.γ X Y :=
    hd.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
      (mul_le_mul_of_nonneg_left hb h₃.le)) le_rfl)
  have he' := he.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  unfold cost budget strengthCap
  dsimp only
  gcongr

theorem reduce (D : Switches ι α) (hb : D.Built) (hp : p.Fits L Q)
    (hr : 0 < r) (hu : r ≤ 1/2) (hr' : r ≤ κ) (hu' : κ ≤ 1/2)
    (he : 0 < η) (hl : η ≤ r) (hc : p.b*(2*p.n*δ) ≤ 1) (hl₁ : ∀ i, 0 ≤ l i) (hl₂ : ∀ i, l i ≤ δ)
    (hd : 0 ≤ δ) (hm : flow l univ ≤ 1) (d : ℕ) (hq : ∀ x, |q x| ≤ 1)
    (s : α → Site L) (m F : ℕ) :
    let S := uniformPins α hr hu
    let T := uniformPins α (show (0:ℝ) < 1/(2*p.n) by have := hp.reach; positivity)
      (pair_retention hp)
    probesMean D S q ≤ X → probesSquare D S q ≤ Y → selfMean D q ≤ X →
    probesMean D T q ≤ X →
    |meanGap D S l q d| ≤ factor d * cost p α m δ r X Y (roundRisk D η κ s Q m F p.k p.R p.δ) := by
  intro S T ha hy ht hw
  have hk := hr.trans_le hr'
  let J := uniformPins α hk hu'
  let K : Spray α := ⟨fun _ => r/κ,fun _ =>
    ⟨by positivity,(div_le_one hk).mpr hr'⟩⟩
  have hm' (x) : S.p x = J.p x * K.p x := by
    change r = κ * (r/κ); field_simp
  exact (blend_bound D S J K hb hp (fun _ => rfl) (fun _ => rfl) hm' he
    (hl.trans hr') hu' hc hl₁ hl₂ hd hm hq s m F d).trans
    (mul_le_mul_of_nonneg_left (cost_le hp hr.le hd _ _ ha hy ht hw
    (early_mean D S (fun _ => rfl) hr.le hp.loss _ _) (signal_mean D S T hb (fun _ => rfl)
      (fun _ => rfl) hp.reach _)) (zero_le_one.trans (factor_ge d)))

theorem share (D : Switches ι α) (hb : D.Built) (hf : Embedded D s q₃)
    (hq : Crowded s Q) (h : Adequate u L Q m F η) (hp : p.Fits L Q)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * coverRisk D η s Q m F) 0)
    (hr : η ≤ r) (hr' : r ≤ 1/2) (hk : r ≤ κ) (hk' : κ ≤ 1/2)
    (hc : p.b*(2*p.n*δ) ≤ 1) (hl₁ : ∀ i, 0 ≤ l i) (hl₂ : ∀ i, l i ≤ δ)
    (hd : 0 ≤ δ) (hm : flow l univ ≤ 1) (d : ℕ)
    (hn : η ≤ 1/(2*p.n)) (j : Axis) (c : Toss ι) :
    let G := (flow (q₃ j) univ ^ 2)^2
    let Y := baseMass s q₃ (D.run c) ^ 2
    |meanGap D (uniformPins α (h.density.trans_le hr) hr') l (q₃ j) d| ≤
      factor d * cost p α m δ r (sharedCost L u.W G Y) (fourthCost L u.W G Y)
        (roundRisk D η κ s Q m F p.k p.R p.δ) := by
  intro G Y
  have ho' := compared_opening D ho
  refine reduce D hb hp (h.density.trans_le hr) hr' hk hk' h.density hr
    hc hl₁ hl₂ hd hm d
    (fun x => (hf.2 j c x).1) s m F ?_ ?_ ?_ ?_
  · exact shared_probes D hb hf hq h ho' j c hr _ hr'
  · exact probes_shared D hb hf hq h ho' j c hr _ hr'
  · exact first_shared _ (fair ι).total _ (moment_plan D hb hf hq h ho' j c)
  exact shared_probes D hb hf hq h ho' j c hn _ (pair_retention hp)

end Mott.Wind.Resolvent.Lace
