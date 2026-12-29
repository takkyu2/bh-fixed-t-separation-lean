module

public import Sweep.PatchEdges
public import Winding.Gauge

/-! # Around any prescribed site the same open cube has a chart in every large torus -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Patch
set_option synthInstance.maxSize 512

variable {L P R K n m : ℕ} {x y : Site L} {a b : Site P} {r : ℝ}

def width (R : ℕ) := 2*R+3

instance width_ne (R : ℕ) : NeZero (width R) := ⟨by unfold width; omega⟩

def origin (R : ℕ) : Site (width R) := fun _ => ⟨R+1,by unfold width; omega⟩

def core (P : ℕ) : Finset (Site P) := univ.filter fun x => Interior x 1

def locate (F : Frame P L) : Site P ↪ Site L := ⟨F.loc,F.injective⟩

theorem locate_window (F : Frame P L) : (core P).map (locate F) = F.window := by
  rw [Finset.map_eq_image]
  rfl

theorem same_cube [NeZero L] (F : Frame P L) (r : ℝ) :
    Same (locate F) (core P) (cubicGraph P) (cubicGraph L) (cubicRates P r) (cubicRates L r) := by
  have hp := F.lower
  have hl := F.le
  exact same_of_ahead (by omega) (by omega)
    (fun x hx i => (F.ahead_loc ((mem_filter.mp hx).2 i).2).symm) r

variable [NeZero L]

def centred (hL : width R ≤ L) (x : Site L) : Frame (width R) L where
  start := x - fun i => ((origin R) i).castLE hL
  le := hL
  lower := by unfold width; omega

@[simp] theorem centred_origin (hL : width R ≤ L) (x : Site L) :
    locate (centred hL x) (origin R) = x := by
  funext i; simp [locate,Frame.loc,centred]

theorem centred_cover (hL : width R ≤ L) (hxy : separation x y ≤ R) : y ∈ (centred hL x).window := by
  let F := centred hL x
  have he (i : Axis) : ((x - F.start) i).val = R+1 := by
    simp [F,centred,origin]
  have hc : Wind.cushioned R F.start x := by
    intro i
    rw [he]
    unfold width at hL
    omega
  have hh := Wind.separated_local hc hxy
  have hi (i : Axis) : 1 ≤ ((y - F.start) i).val ∧ ((y - F.start) i).val + 1 < width R := by
    have hd := hh i
    unfold BoxGrid.coords at hd
    rw [he] at hd
    unfold width
    omega
  let u : Site (width R) := fun i => ⟨((y - F.start) i).val,by have := hi i; omega⟩
  refine F.mem_window.mpr ⟨u,fun i => hi i,?_⟩
  funext i
  change F.start i + (y - F.start) i = y i
  simp

end Mott.Patch

