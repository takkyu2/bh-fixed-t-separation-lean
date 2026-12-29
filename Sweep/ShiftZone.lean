module

public import Sweep.SyncCrop
public import Sweep.SpaceShift

/-! # Interior coordinates and distances in translated boxes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Atlas
set_option synthInstance.maxSize 512

open BoxGrid Atlas Chime Wind.Resolvent
variable {L H r k l : ℕ} [NeZero L] {o x y : Site L} {ℓ : Layout H}
  {X Y Z : Point} (off : Site L)

def district (H : ℕ) (off x : Site L) := parent H (coords (x-off))

theorem offset_sep (x y : Site L) : separation (x-off) (y-off) = separation x y := by
  rw [sub_eq_neg_add,sub_eq_neg_add]
  exact Sweep.Chain.translate_sep x y (-off)

theorem offset_step (he : y ∈ (cubicGraph L).hood x) :
    y-off ∈ (cubicGraph L).hood (x-off) := by
  have hd : separation (x-off) (y-off) ≤ 1 := (offset_sep off x y).trans_le (Book.edge_dist he)
  by_cases h : x-off = y-off
  · rw [h]; exact mem_insert_self _ _
  obtain ⟨e,hh,hf,_⟩ := step_toward h
  have hv := sep_zero_iff.mp (show separation (dst e) (y-off) = 0 by omega)
  rw [← hh,← hv]
  exact cubicGraph_edge e

theorem district_near (hz : ℓ.zoned L) (hx : district H off x ∈ ℓ.blocks)
    (he : y ∈ (cubicGraph L).hood x) : Near 1 (district H off x) (district H off y) :=
  close_box ℓ.width (coords_near ((hz _ hx).inner ℓ.width) (offset_step off he)) ℓ.width

theorem district_path (hz : ℓ.zoned L)
    (hx : ∀ X, Near r (district H off x) X → X ∈ ℓ.blocks) (hy : separation x y ≤ r) :
    Near r (district H off x) (district H off y) := by
  rw [sep_symm] at hy
  induction r generalizing y with
  | zero =>
    rw [sep_zero_iff.mp (Nat.eq_zero_of_le_zero hy)]
    exact Near.refl _ _
  | succ r ih =>
    by_cases ha : y = x
    · rw [ha]; exact Near.refl _ _
    obtain ⟨e,hh,hf,_⟩ := step_toward ha
    have hd := ih (y := dst e) (fun X h => hx X (h.mono (by omega))) (by omega)
    have he : y ∈ (cubicGraph L).hood (dst e) := by
      rw [← hh]; exact (cubicGraph L).flip (cubicGraph_edge e)
    exact hd.trans (district_near off hz (hx _ (hd.mono (by omega))) he)

theorem district_span (hh : 0 < H) (hx : Near r (district H off x) (district H off y)) :
    separation x y ≤ 3*((r+1)*H) := by
  rw [← offset_sep off]
  refine (sum_le_sum (g := fun _ => (r+1)*H) ?_).trans_eq (by simp [Axis])
  intro i _
  apply min_le_of_left_le
  have h₁ := parent_cell hh (coords (x-off)) i
  have h₂ := parent_cell hh (coords (y-off)) i
  have h₃ := Nat.mul_le_mul_right H (hx i).1
  have h₄ := Nat.mul_le_mul_right H (hx i).2
  rw [Nat.add_mul] at h₃ h₄
  rw [Nat.succ_mul]
  unfold district at h₃ h₄
  change Nat.dist (coords (x-off) i) (coords (y-off) i) ≤ _
  unfold Nat.dist
  omega

end Mott.Atlas
