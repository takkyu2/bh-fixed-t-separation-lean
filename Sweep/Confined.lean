module

public import Sweep.StackLaw

/-! # A short two-jump component cannot leave the strip without hitting a skipped layer -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


variable {X Y : Finset (Site L)} {l u : Fin (m+1)} {x y : Site L}
  {b f : Fin (k+1)} {z : Film (Site L) K n m}
  {r w h s : ℝ} {R : ℕ} {ι : Type} {I : Finset ι}
  {W : ι → Finset (Site L)} {J : ι → Fin (k+1)}


theorem temporal_step (a : Fin (m+1)) {c e : Cell (Site L) m}
    (he : e ∈ ((cubicGraph L).cylinder m).hood c) :
    ringSep a e.1 ≤ ringSep a c.1 + 1 := by
  rcases mem_insert.mp he with rfl|he
  · exact (ringSep_step a c.1).2
  rcases mem_insert.mp he with rfl|he
  · have hh := (ringSep_step a ((finRotate (m+1)).symm c.1)).1
    rw [apply_symm_apply] at hh; exact hh
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  exact Nat.le_succ _

namespace Weeks
variable (E : Weeks k l₀ m) (D : Calendar τ l₀ d)
  [Fintype τ]

include E in
theorem lower : l₀ ≤ m := by
  have hh := E.size
  rw [Nat.succ_mul] at hh
  omega

theorem safe_inside (hd : 1 ≤ d) (hl : l ∈ (portion (E.book D) b).layers) :
    b.val*(l₀+1) < l.val ∧ l.val+1 < (b.val+1)*(l₀+1) := by
  obtain ⟨t,rfl⟩ := (portion (E.book D) b).mem_layers.mp hl
  have ht : 0 < (D.layer t).val := Nat.pos_of_ne_zero fun he => D.start t (Fin.ext he)
  exact ⟨by change _ < (E.time b (D.layer t)).val; rw [val]; omega,
    (Nat.add_le_add_left hd _).trans_lt (E.room_left D b t)⟩

theorem safe_step (hd : 1 ≤ d) (hl : l ∈ (portion (E.book D) b).layers)
    (hu : ringSep l u ≤ 1) : E.slot b u := by
  have hb := E.safe_inside D hd hl
  have hf : (b.val+1)*(l₀+1) ≤ (k+1)*(l₀+1) := Nat.mul_le_mul_right (l₀+1) b.isLt
  rw [← E.size] at hf
  unfold ringSep Nat.dist at hu
  unfold slot
  omega

variable [NeZero K]

theorem confined (hd : 1 ≤ d) (hw : z ∈ (particles L K n m).objects univ)
    (hj : (l,x) ∈ support z) (hl : E.slot b l)
    (hh : ∀ y u, (u,y) ∈ support z → E.slot b u → u ∈ (portion (E.book D) b).layers) :
    ∀ u y, (u,y) ∈ support z → u ∈ (portion (E.book D) b).layers := by
  have hc : ((cubicGraph L).cylinder m).Connected (support z) := ((Catalogue.mem_objects _).mp hw).2
  let V := (support z).filter fun c => E.slot b c.1
  have hs : ((cubicGraph L).cylinder m).Sealed (support z) V := by
    intro c hu v hv he
    have hh' := temporal_step c.1 he
    rw [show ringSep c.1 c.1 = 0 by simp [ringSep]] at hh'
    obtain ⟨hu',hl'⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hv,E.safe_step D hd (hh _ _ hu' hl') hh'⟩
  have hp : (l,x) ∈ V := mem_filter.mpr ⟨hj,hl⟩
  intro u y hy
  exact hh y u hy (mem_filter.mp (hc.2 _ hj V hs
    (fun _ _ hv => (mem_singleton.mp hv).symm ▸ hp) hy)).2

end Weeks
end Mott
