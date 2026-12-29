module

public import Sweep.ShiftZone

/-! # Centering any physical site in a prescribed interior box -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Atlas
set_option synthInstance.maxSize 512

open BoxGrid Atlas Chime Wind.Resolvent
variable {L H r k l : ℕ} [NeZero L] {o x y : Site L} {ℓ : Layout H}
  {X Y Z : Point} (off : Site L)

def interiorBase (ℓ : Layout H) (r : ℕ) : Point :=
  fun i => ℓ.o i * ℓ.b^ℓ.d + (r+40*ℓ.b^ℓ.n)

def margins (ℓ : Layout H) (r : ℕ) :=
  2*(r+40*ℓ.b^ℓ.n) < ℓ.b^ℓ.d

def inRadius (ℓ : Layout H) := 3*((31*ℓ.b^ℓ.n+1)*H)
def outRadius (ℓ : Layout H) := 3*((ℓ.b^ℓ.d+1)*H)

def placeCenter (ℓ : Layout H) (r : ℕ) (o : Site L) :=
  o - wrap L (BoxGrid.corner H (interiorBase ℓ r))

theorem margins.fits (h : margins ℓ r)
    (hx : Near (r+40*ℓ.b^ℓ.n) (interiorBase ℓ r) X) : X ∈ ℓ.blocks := by
  rw [Layout.blocks,tiles_cube]
  apply cube_mem.mpr
  intro i
  have hi := hx i
  unfold margins at h
  unfold interiorBase at hi
  omega

theorem margins.center (h : margins ℓ r) (hz : ℓ.zoned L) (o : Site L) :
    district H (placeCenter ℓ r o) o = interiorBase ℓ r := by
  have he := hz _ (h.fits (Near.refl _ _))
  rw [district,placeCenter,sub_sub_cancel]
  rw [coords_wrap (fun i => by unfold BoxGrid.corner; have := he i; have := ℓ.width; omega)]
  exact parent_corner ℓ.width _

theorem margins.surround (h : margins ℓ r) (hz : ℓ.zoned L) (o : Site L) :
    Surround ℓ (district H (placeCenter ℓ r o)) o (inRadius ℓ) r (outRadius ℓ) := by
  let off := placeCenter ℓ r o
  have hu (X) (hx : Near (r+40*ℓ.b^ℓ.n) (district H off o) X) : X ∈ ℓ.blocks := by
    rw [show district H off o = _ from h.center hz o] at hx
    exact h.fits hx
  refine ⟨?_,?_,fun _ _ hx => district_span off ℓ.width hx⟩
  · intro y hy X hx
    exact hu _ ((district_path off hz (fun _ hh => hu _ (hh.mono (by omega))) hy).trans hx)
  intro y hy
  have hx := hu _ (Near.refl _ _)
  apply district_span off ℓ.width
  rw [Layout.blocks,tiles_cube] at hx hy
  intro i
  have h₁ := cube_mem.mp hx i
  have h₂ := cube_mem.mp hy i
  unfold off at *
  omega

theorem inRadius_pos (ℓ : Layout H) : 1 ≤ inRadius ℓ := by
  have := ℓ.width
  unfold inRadius
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem margins.enough (h : margins ℓ r) : r+1 ≤ outRadius ℓ := by
  unfold margins at h
  have hv := Nat.le_mul_of_pos_right (ℓ.b^ℓ.d+1) ℓ.width
  unfold outRadius
  omega

end Mott.Atlas
