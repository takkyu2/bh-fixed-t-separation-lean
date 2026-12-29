module

public import Sweep.LiveMatrix
public import Sweep.ChainInverse

/-! # The integrated exit potential as the transpose matrix solution -/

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


open Sweep.Chain

variable {L Q : ℕ} {r : ℝ}

open Spray

variable (S : Spray α)

theorem incoming_ends (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) (hz : z ∈ B) :
    incoming D S B q (D.run c z) = (leaving D S B q z +
      leaving D S B q ((D.run (complement D B c)).symm (D.run c z)))/2 := by
  have hl (x : α) (hx : x ∈ B) := leaving_eq D S (portion_pos D S hs hc) q hx
  rcases split_at D B z with hg|⟨i,h₁,h₂,h⟩
  · have he : (D.run (complement D B c)).symm (D.run c z) = z :=
      by rw [← complement_single D hb c hg,Equiv.symm_apply_apply]
    rw [he,hl _ hz,incoming_single D S hs hb hc q hz hg]
    ring
  obtain ⟨hu,hv⟩ := complement_pair D hb c h₁ h₂
  obtain ⟨ha,hb'⟩ := incoming_pair D S hs hb hc h₁ h₂ q
  rcases h with rfl|rfl
  · rw [ha,← hv,Equiv.symm_apply_apply,hl _ h₁,hl _ h₂]
  rw [hb',← hu,Equiv.symm_apply_apply,hl _ h₁,hl _ h₂,add_comm
    (biasIn D S B q (D.right i) + q (D.right i))]

theorem incoming_matrix (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) (z : B) :
    incoming D S B q z = ((live D B c)ᵀ *ᵥ fun x => leaving D S B q x) z := by
  rw [live_transition D hb hc]
  let w := (D.run c).symm z
  have hw : w ∈ B := (closed hc w).mp (by simp [w])
  simpa only [w,Equiv.apply_symm_apply] using incoming_ends D S hs hb hc q hw

def datum (B : Finset α) (q : α → ℝ) : B → ℝ := fun x => q x

theorem leaving_tilt (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (q : α → ℝ) :
    Tilt (live D B c)ᵀ (1-r) (datum B q) (datum B (leaving D S B q)) := by
  intro z
  unfold datum
  rw [leaving_eq D S (portion_pos D S hs hc) q z.property,biasIn,hr,
    incoming_matrix D S hs hb hc,add_comm]

end Mott.Wind.Resolvent
