module

public import Sweep.Spray

/-! # Changing a single pin and retaining the incoming color -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] [DecidableEq α]

namespace Spray
variable {P Q R B : Finset α} {f : Perm α} {i x : α}

omit [DecidableEq α] [Fintype α] in
theorem arc_less (ht : P ⊆ Q) (hi : i ∈ P) (ha : Arc f Q i x) :
    Arc f P i x := by
  induction ha with
  | start _ => exact .start hi
  | pass _ hy ih => exact ih.pass (fun h => hy (ht h))

omit [DecidableEq α] in
theorem alone (ha : Arc f Q x (f.symm x)) (hi : i ∈ Q) (hs : f.SameCycle i x) :
    x = i := by
  have he : Perm.SameCycle f.symm x i := by
    rw [show f.symm = f⁻¹ by rfl,Perm.sameCycle_inv]
    exact hs.symm
  refine Arc.stop (follow (A := Arc f Q x) (.start ha.mem) he ?_) hi
  intro z hz
  by_cases ht : z ∈ Q
  · rwa [← hz.stop ht]
  exact Arc.back (by simpa only [apply_symm_apply] using hz : Arc f Q x (f (f.symm z)))
    (by rwa [apply_symm_apply])

def signAt (R B : Finset α) (x : α) : ℝ := flag (x ∈ R) - flag (x ∈ B)

def colour (f : Perm α) (P R B : Finset α) (x : α) : ℝ :=
  sent f P R x - sent f P B x

omit [DecidableEq α] [Fintype α] in
theorem read_arc (ha : Arc f P i x) : colour f P R B x = signAt R B i := by
  rw [colour,ha.sent_eq,ha.sent_eq]; rfl

omit [DecidableEq α] in
theorem change_pin (h : ∀ z, z ∈ Q ↔ z = x ∨ z ∈ P) (hx : x ∉ P) :
    colour f Q R B (f.symm x) =
      colour f P R B (f.symm x) + signAt R B x * flag (¬Live f P x) := by
  have ht : P ⊆ Q := fun z hz => (h z).mpr (.inr hz)
  have hq := (h x).mpr (Or.inl rfl)
  have hl : Live f Q (f.symm x) := ⟨x,hq,Perm.sameCycle_symm_apply_right.mpr .rfl⟩
  obtain ⟨i,hi⟩ := hl.arc
  rw [read_arc hi]
  have hs := Perm.sameCycle_symm_apply_right.mp hi.same
  rcases (h i).mp hi.mem with rfl|hp
  · have hd : ¬Live f P i := by
      rintro ⟨j,hj,he⟩
      exact hx ((alone hi (ht hj) he).symm ▸ hj)
    have hd' : ¬Live f P (f.symm i) := by
      rintro ⟨j,hj,he⟩
      exact hd ⟨j,hj,Perm.sameCycle_symm_apply_right.mp he⟩
    rw [colour,sent_dead hd',sent_dead hd',flag_one hd]; ring
  · have hl' : Live f P x := ⟨i,hp,hs⟩
    rw [read_arc (arc_less ht hp hi),flag_zero (not_not.mpr hl')]; ring

end Spray
end Mott
