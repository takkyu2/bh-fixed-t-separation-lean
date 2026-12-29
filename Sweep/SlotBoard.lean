module

public import Sweep.SlotLeg
public import Sweep.MomentFilm

/-! # Comparing the physical winding cutoff to missed displacement on a board -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero (3*H)] [NeZero p] [DecidableEq τ]
  (ha : B.Aligned π) (g : Garden H L) (off : Site L) (w : Fin (k+1) → Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A₀ : Fin (k+1) → Point → Prop}


open Stack Wind.Resolvent Sweep.Chain
variable {D : Calendar τ l₀ d} {c : Toss B.Mark} {l F m₀ : ℕ}


variable {a₁ a₂ : Fin p}
  {V : Toss B.Mark → Port ((k+1)*p) N M → Fin p}

variable [Fintype τ] {P : Finset (activeFilm B)} {x : activeFilm B} {o : Site L}

open Cylinder Wind.Scale Short
variable {η : ℝ} {m₁ : ℕ} {u : Cutoffs}
variable (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε)


open Wind Wind.Recorder
variable {ρ r₀ : ℝ} {H₀ : ℕ}


def boardBelow (ρ : ℝ) (π : Reel p n m) (i : Axis) :=
  (L:ℝ)^2 * (fair B.Mark).law.eval (fun c =>
    below ρ (sectionAt (0,0)) (filmD B.slots (seam i) B.z) ((B.contacts.circuit π).run c))

omit [NeZero (3*H)] [NeZero L] [DecidableEq τ] [Fintype τ] [NeZero p] in
theorem below_disp (hf : B.chart.Follows π) (ρ : ℝ) (i : Axis) :
    (L:ℝ)^2 * below ρ (sectionAt (0,0)) (filmD B.slots (seam i) B.z) (dial π) =
      below ρ (sectionAt (0,0)) (disp B i) (dial π) := by
  rw [below_sum,below_sum,mul_sum]
  refine sum_congr rfl fun A hA => ?_
  split
  · have he := loop_sum hA (fun z => ((B.chart.site z i).val:ℝ))
    unfold Chart.Follows at hf
    simp only [hf] at he
    unfold Wind.cost disp
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,he,add_sub_cancel_right,mul_pow]
  exact mul_zero _

omit [NeZero L] [NeZero (3*H)] in
theorem rough_below (hf : B.chart.Follows π) (ρ : ℝ) (i : Axis) :
    B.boardBelow ρ π i ≤ (#(activeFilm B):ℝ)^4 := by
  rw [boardBelow,← Weighted.eval_mul]
  refine Weighted.eval_upper _ (fair _).total fun c _ => ?_
  rw [Contacts.circuit_run,below_disp B (B.contacts.change_follows c hf)]
  refine (below_bound _ _ _ _).2.trans ?_
  rw [← reduced_self _ (off_disp B i)]
  have hr := rough_self ((smallCircuit B π).run c) (q := currents (disp B) (activeFilm B) i)
    (fun z => ((active_embedding B hf).2 i c z).1)
  rw [Fintype.card_coe,show (4:ℕ) = 2*2 by rfl,pow_mul] at hr
  have he := le_of_sq_le_sq hr (sq_nonneg _)
  simp only [smallCircuit,compressed,Contacts.circuit_run] at he
  refine he.trans ?_
  exact_mod_cast Nat.pow_le_pow_right (card_pos.mpr ⟨_,(rowLabel B 0).property⟩) (by decide : 2 ≤ 4)

include ha α in
omit [NeZero (3*H)] in
theorem below_missed (hcal : B.cal = h.book D)
    (hs : GateSizes ℓ k N M l J m₀ m₁ L η)
    (ht : B.boundedBands h (inRadius ℓ)) (hJ : B.crowdedFilm J)
    (hp : 0 < r₀) (hr : r₀ ≤ 1/2) (he : ρ*p*m₁*r₀ ≤ 1/2) (i : Axis) :
    B.boardBelow ρ π i ≤ 2 * missedPower (smallCircuit B π)
      (uniformPins (activeFilm B) hp hr) (currents (disp B) (activeFilm B) i) := by
  rw [boardBelow,← Weighted.eval_mul,missedPower,Wind.Resolvent.blend,Weighted.paired_eval,← Weighted.eval_mul]
  refine Weighted.eval_mono _ fun c _ => ?_
  have ht' := cap_below (sectionAt (0,0)) (B.active_hits (B.contacts.replace c π))
    (off_disp B i) (B.clip_card h α ha hcal hs ht hJ c) hp hr he
  rw [Contacts.circuit_run,below_disp B (B.contacts.change_follows _ ha.follows)]
  simp only [smallCircuit,compressed,Contacts.circuit_run]
  exact ht'

end Book
end Mott
