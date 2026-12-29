module

public import Sweep.ThinTrace
public import Sweep.MissedPlan

/-! # Remove the small components before evaluating the signed trace -/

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




def shellCharge (Q m : ℕ) (R : ℝ) :=
  1 + Q + 6*R^2*(Q:ℝ)^2 + 2*(6144000*Q*(m:ℝ)^2)*Q

def traceLoss (L Q J N m : ℕ) (R Y : ℝ) :=
  thinTrace Q J N * (2 * (shellCharge Q m R * (L:ℝ)^3)^2 + 8*Y) / (L:ℝ)^4

omit [NeZero L] in
theorem traceLoss_pos (L Q J N m : ℕ) (R : ℝ) {Y : ℝ} (hy : 0 ≤ Y) :
    0 ≤ traceLoss L Q J N m R Y := by
  have := thinTrace_pos Q J N
  unfold traceLoss; positivity

omit [NeZero L] in
theorem traceLoss_mono (L Q J N m : ℕ) (R : ℝ) {X Y : ℝ} (hy : X ≤ Y) :
    traceLoss L Q J N m R X ≤ traceLoss L Q J N m R Y := by
  have := thinTrace_pos Q J N
  unfold traceLoss; gcongr

theorem short_trace_zero (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hf : Embedded D s q₃) (hm : 8*m+3 ≤ L) (j : Axis) :
    kernelTrace D S B (q₃ j) = kernelTrace D S (corePart D m B) (q₃ j) ∧
      flow (q₃ j) B = flow (q₃ j) (corePart D m B) := by
  have hi := core_isolated D hc m
  have ha := mesh_invariant (isolated_rest D hc hi).2.1
  have he := small_exact D hb hc hf hm j
  rw [trace_add D S hs hb hc hr hi,gauge_trace D S hs ha he,zero_add]
  refine ⟨rfl,?_⟩
  have hz := exact_zero D he ha (Subset.refl _)
  unfold flow at hz ⊢
  rw [← sum_sdiff hi.1,hz,zero_add]

omit [Fintype ι] in
theorem core_charge (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hf : Embedded D s q₃) (hm : 8*m+3 ≤ L) (hq : Crowded s Q) (hQ : 1 ≤ Q)
    (R : ℝ) (j : Axis) (hδ : 0 ≤ δ) :
    let C := corePart D m B
    ((L:ℝ)^3 + #C + chargeMass s q₃ C)^2 ≤
      2*(shellCharge Q m R * (L:ℝ)^3)^2 + 8*((quartModes s q₃ R j hδ).mass B)^2 := by
  intro C
  have ha := mesh_invariant (isolated_rest D hc (core_isolated D hc m)).2.1
  have hb' := (primitive_vector ha (primitive_outside D hb hc hf hm) (hf.1 c) hq hQ).trans
    (mul_le_mul_of_nonneg_left (crowded_card hq _) (by positivity))
  have ht := quart_full hq (fun i z => (hf.2 i c z).1) R j hδ B
  let u := shellCharge Q m R * (L:ℝ)^3
  let w := (quartModes s q₃ R j hδ).mass B
  have he : (L:ℝ)^3 + #C + chargeMass s q₃ C ≤ u + 2*w := by
    dsimp only [u,shellCharge,w,C]
    linarith only [charge_swap s q₃ (core_subset D m B),crowded_card hq (corePart D m B),ht,hb']
  have := charge_pos s q₃ C
  refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
  change (u+2*w)^2 ≤ 2*u^2 + 8*w^2
  linarith only [sq_nonneg (u-2*w)]

end Mott.Wind.Resolvent
