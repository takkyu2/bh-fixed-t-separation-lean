module

public import Sweep.LaneOrder

/-! # Exact identification of cycles at the physical time section -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {ι τ : Type} {p k N M : ℕ}

namespace Lane
variable [DecidableEq ι] (D : Stage ι (Fin (k+1) × τ) p)
  (α : Stamp N M ≃ τ) (c : Toss ι) (ξ : Wiring p)

def unfoldAt (u : Fin ((k+1)*p)) : Port p 0 k :=
  (((view u).1,0),(view u).2)

omit [DecidableEq ι] in
theorem unfold_step (u : Fin ((k+1)*p)) :
    unfoldAt ((next k ξ * turn ((level D α).reel c)) u) =
      tours D α c ξ (unfoldAt u) := by
  obtain ⟨b,a,he⟩ : ∃ b a, join b a = u := ⟨_,_,join_view u⟩
  subst u
  rw [Perm.mul_apply,level_turn,next_apply,tours,unfoldAt,view_join,unfoldAt,view_join]
  change _ = dial (outer _ _) ((b,Fin.last 0),a)
  rw [dial_apply,tick_edge,outer,Perm.mul_apply,seamOnly]
  simp [terminal,move]

theorem vehicle_section :
    SectionOf (vehicle D α c ξ) (ξ * cascade (fun i => turn (batch D α c i)))
      (initial k N M) := by
  intro a b
  constructor
  · intro h
    have hh := ((level D α).machine_section (next k ξ) c (join (0 : Fin (k+1)) a)
      (join (0 : Fin (k+1)) b)).mp h
    let f := tours D α c ξ
    have he := follow (A := fun u => f.SameCycle (sectionAt (0,0) a) (unfoldAt u))
      (by simp [unfoldAt,sectionAt]; exact .rfl) hh (fun z hz => by
        rw [unfold_step]; exact Perm.sameCycle_apply_right.mpr hz)
    have hg : f.SameCycle (sectionAt (0,0) a) (sectionAt (0,0) b) := by
      simp only [unfoldAt,view_join] at he
      exact he
    unfold f tours at hg
    rwa [dial_section,outer_period] at hg
  intro h
  exact follow (A := fun z => (vehicle D α c ξ).SameCycle (initial k N M a)
    (initial k N M z)) .rfl h (fun z hz => by
      rw [← return_label D α c ξ z]; exact Perm.sameCycle_pow_right.mpr hz)

theorem vehicle_tags (z : Port ((k+1)*p) N M) :
    (view (vehicle D α c ξ z).2).1 =
      if z.1 = terminal N M then finRotate _ (view z.2).1 else (view z.2).1 := by
  rcases z with ⟨⟨i,l⟩,u⟩
  obtain ⟨b,a,he⟩ : ∃ b a, join b a = u := ⟨_,_,join_view u⟩
  subst u
  let F := level D α
  change (view (dial (seamOnly N M (next k ξ)) (F.flip c ((i,l),join b a))).2).1 = _
  rw [← F.step_apply,level_step,dial_apply,seamOnly]
  by_cases h : (i,l) = terminal N M <;> simp [h]

end Lane
end Mott
