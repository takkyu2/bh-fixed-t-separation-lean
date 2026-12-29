module

public import Sweep.ThinCore

/-! # Pointwise bound on the cross term from restoring an unmarked loop -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet




theorem core_trace_loss (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2) (hf : Embedded D s q₃)
    (hq : Crowded s Q) (ha : QuartSize L Q J N m t R δ) (j : Axis)
    (ho : ¬outlier D (r/4096) s Q m c B) :
    let C := corePart D m B
    (kernelTrace D S B (q₃ j) - principal S r C * flow (q₃ j) B)^2 ≤
      traceLoss L Q J N m R ((quartModes s q₃ R j ha.nonneg).mass B ^ 2) := by
  intro C
  obtain ⟨hj,hn,hl,hm,hQ,_⟩ := ha.size
  obtain ⟨he,hz⟩ := short_trace_zero D S hs hb hc hr hf hm j
  rw [he,hz]
  by_cases h : C = ∅
  · change (kernelTrace D S C _ - principal S r C * flow _ C)^2 ≤ _
    rw [h]
    simpa [kernelTrace,flow] using traceLoss_pos L Q J N m R
      (sq_nonneg ((quartModes s q₃ R j ha.nonneg).mass B))
  obtain ⟨_,b,hg⟩ := of_not_not (fun hn => ho ⟨h,hn⟩)
  have hi := mesh_invariant (core_isolated D hc m).2.1
  have ht := hg.thin_trace (live_markov D hb hi) (live_cubic D hf C c)
    hj hn hl j (renewal_matrix D S hs hb hi hr) (by linarith) (by linarith)
  dsimp only [currents] at ht
  rw [live_trace D S hs hi,live_principal S hr,datum_sum,Fintype.card_coe] at ht
  rw [traceLoss,le_div_iff₀ (pow_pos (Sweep.Current.side_pos L) _),mul_comm]
  exact ht.trans (mul_le_mul_of_nonneg_left (core_charge D hb hc hf hm hq hQ R j ha.nonneg)
    (thinTrace_pos _ _ _))

theorem drift_cross (x y z a : ℝ) (ha : 0 ≤ a) :
    x*(y-z) ≤ x^2/2 + y^2 + (z-a*x)^2 := by
  linarith only [sq_nonneg (x-2*y),sq_nonneg (x+2*(z-a*x)),mul_nonneg ha (sq_nonneg x)]

theorem sample_drift (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2) (hf : Embedded D s q₃)
    (hq : Crowded s Q) (ha : QuartSize L Q J N m t R δ) (j : Axis) :
    let q := q₃ j
    let x := flow q B
    x * (flow q univ - kernelTrace D S B q) ≤ x^2/2 + flow q univ^2 +
      traceLoss L Q J N m R ((quartModes s q₃ R j ha.nonneg).mass B ^ 2) +
      (#(univ : Finset α) * (1/r+1):ℝ)^2 * flag (outlier D (r/4096) s Q m c B) := by
  intro v x
  by_cases ho : outlier D (r/4096) s Q m c B
  · rw [flag_one ho,mul_one,add_right_comm]
    have hq' : ∀ y, |v y| ≤ 1 := fun y => (hf.2 j c y).1
    have ht := (trace_worst D S hs hb hc hr hp (by linarith) hq').trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (subset_univ B))) (by positivity))
    have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hh
    have he := drift_cross x (flow v univ) (kernelTrace D S B v) 0 le_rfl
    rw [zero_mul,sub_zero] at he
    exact (he.trans (add_le_add le_rfl hh)).trans (le_add_of_nonneg_right
      (traceLoss_pos _ _ _ _ _ _ (sq_nonneg _)))
  rw [flag_zero ho,mul_zero,add_zero]
  have he : 0 ≤ principal S r (corePart D m B) := by
    unfold principal flow
    exact div_nonneg (by linarith) (mul_nonneg zero_le_two
      (sum_nonneg fun y _ => (hr y).symm ▸ hp.le))
  exact (drift_cross _ _ _ _ he).trans (add_le_add le_rfl
    (core_trace_loss D S hs hb hc hr hp hu hf hq ha j ho))

end Mott.Wind.Resolvent
