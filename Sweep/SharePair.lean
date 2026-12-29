module

public import Sweep.ShareCharge

/-! # An explicit covariance estimate with no unevaluated arc moments -/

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


def pairBill (p : PairSettings) (α : Type) [Fintype α] (m : ℕ) (r X Y Φ : ℝ) :=
  covBudget p (Fintype.card α) (p.error α m) r X Y
    (earlyBudget (Fintype.card α) p.n r p.γ X Y) (16*r^2*(p.n:ℝ)^3 * X) Φ

omit [NeZero L] in
theorem pairBill_le (hp : p.Fits L Q) (hr : 0 ≤ r) (m : ℕ) (Φ : ℝ)
    {a b t w : ℝ} (ha : a ≤ X) (hb : b ≤ Y) (ht : t ≤ X) (hw : w ≤ X)
    (hd : A ≤ earlyBudget (Fintype.card α) p.n r p.γ t b)
    (he : B ≤ 16*r^2*(p.n:ℝ)^3 * w) :
    covBudget p (Fintype.card α) (p.error α m) r a b A B Φ ≤ pairBill p α m r X Y Φ := by
  have h₁ := hp.coarse
  have h₂ := hp.ratio
  have h₃ := hp.loss
  have h₄ := hp.floor
  have h₅ := hp.error_nn α m
  have hd' : A ≤ earlyBudget (Fintype.card α) p.n r p.γ X Y :=
    hd.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
      (mul_le_mul_of_nonneg_left hb h₃.le)) le_rfl)
  have he' := he.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  unfold pairBill covBudget
  gcongr

omit [NeZero L] in
theorem pair_retention (hp : p.Fits L Q) : 1 / (2*(p.n:ℝ)) ≤ 1/2 := by
  have hn : (1:ℝ) ≤ p.n := by exact_mod_cast hp.reach
  exact div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)

theorem reduced_pair (D : Switches ι α) (hb : D.Built) (hp : p.Fits L Q)
    (hr : 0 < r) (hu : r ≤ 1/2) (hr' : r ≤ κ) (hu' : κ ≤ 1/2)
    (he : 0 < η) (hl : η ≤ r) {q : α → ℝ} (hq : ∀ x, |q x| ≤ 1)
    (s : α → Site L) (m F : ℕ) :
    let S := uniformPins α hr hu
    let T := uniformPins α (show (0:ℝ) < 1/(2*p.n) by have := hp.reach; positivity)
      (pair_retention hp)
    probesMean D S q ≤ X → probesSquare D S q ≤ Y → selfMean D q ≤ X →
    probesMean D T q ≤ X →
    |covariance D S q| ≤ pairBill p α m r X Y (roundRisk D η κ s Q m F p.k p.R p.δ) := by
  intro S T ha hc ht hw
  have hk := hr.trans_le hr'
  let J := uniformPins α hk hu'
  let K : Spray α := ⟨fun _ => r/κ,fun _ =>
    ⟨by positivity,(div_le_one hk).mpr hr'⟩⟩
  have hm (x) : S.p x = J.p x * K.p x := by
    change r = κ * (r/κ); field_simp
  exact (covariance_reduction D S J K hb hp (fun _ => rfl) (fun _ => rfl) hm he
    (hl.trans hr') hu' hq s m F).trans (pairBill_le hp hr.le _ _ ha hc ht hw
    (early_mean D S (fun _ => rfl) hr.le hp.loss _ _) (signal_mean D S T hb (fun _ => rfl)
      (fun _ => rfl) hp.reach _))

end Mott.Wind.Resolvent
