module

public import Sweep.CubeRing

/-! # Finite support at every skipped or excluded slot -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] {x y k : Site L} {R : ℝ}
open Tags
variable {n : ℕ} {F : Site L → Site L → ℝ} {A : (Site L → ℝ) → ℝ}

open Sweep.Chain
variable {X : Type} [Fintype X] {s : X → Site L} {q : X → ℝ} {Q : ℕ}

open Wind Wind.Resolvent
variable {f : Perm X} {B P : Finset X} {z w : X}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι X)
  {c : Toss ι} {q₃ : Axis → X → ℝ}

omit [Fintype ι] [NeZero L] in
theorem excluded_radius (hb : D.Built) (hf : Embedded D s q₃)
    (hc : Wind.Resolvent.mesh (D.run c) P = B)
    (hz : z ∈ B \ corePart D n B) (hw : w ∈ loop (D.run c) z) :
    separation (s z) (s w) ≤ n := by
  have hi := isle_sealed D hb hc z c (mesh_invariant (closed hc))
  have he := follow (at_isle D (mem_sdiff.mp hz).1) (mem_loop.mp hw) (fun x => (hi.2.1 x).mpr)
  exact (isle_radius D hb hc hf (mem_sdiff.mp hz).1 he).trans (isle_card D hz)

omit [Fintype ι] [NeZero L] in
theorem skipped_radius (hb : D.Built) (hf : Embedded D s q₃)
    (hz : z ∈ skipped D n c P) (hw : w ∈ loop (D.run c) z) :
    separation (s z) (s w) ≤ n := by
  exact excluded_radius D hb hf (add_one (D.run c) P z)
    (mem_sdiff.mpr ⟨mem_union_right _ (own _ _),(mem_filter.mp hz).2⟩) hw

omit [Fintype X] [NeZero L] in
theorem action_price (R : ℝ) (s : X → Site L) (q₃ : Axis → X → ℝ) (B : Finset X) :
    partialMass R s q₃ B =
    ∑ i, lowPrice R (amplitude (action (Resolvent.place s B) (datum B (q₃ i)))) := by
  simp only [partialMass,tested,scan,lowPrice,div_eq_inv_mul]
  refine sum_congr rfl fun i _ => congrArg (((L^3:ℕ):ℝ)⁻¹ * ·) (sum_congr rfl fun k _ => ?_)
  rw [Fintype.sum_bool,Sweep.Current.norm_square]
  simp only [amplitude,action,Resolvent.place,datum,← datum_sum,modeR_mul,sectionR,
    Bool.false_eq_true,↓reduceIte]

end Mott.Spatial
