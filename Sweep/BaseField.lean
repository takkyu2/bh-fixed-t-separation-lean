module

public import Sweep.BaseCharge

/-! # Testing antisymmetric bond currents on compressed films -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d Q J N M t : ℕ} {r w h ε R : ℝ}

open Sweep.Current Sweep.Bose


def jumpR (i : Axis) (x y : Site L) :=
  L * seam i x y + ((y i).val:ℝ) - (x i).val

def bondField (i : Axis) (f : Site L → ℝ) (x y : Site L) :=
  jumpR i x y * f (if jumpR i x y < 0 then y else x)

theorem bond_edge (hL : 3 ≤ L) (i : Axis) (f : Site L → ℝ) (e : Edge L) :
    bondField i f (src e) (dst e) = oriented i f e := by
  have hh : ((dst e i).val:ℝ) - (src e i).val + L * (across e i:ℝ) = (Mott.step e i:ℝ) := by
    exact_mod_cast edge_lift e i
  have ht : jumpR i (src e) (dst e) = (Mott.step e i:ℝ) := by
    rw [jumpR,seam_edge hL]
    linarith only [hh]
  rw [bondField,ht,oriented]
  obtain ⟨x,j,b⟩ := e
  by_cases ha : j = i <;> cases b <;>
    norm_num [src,dst,Mott.step,Sweep.signStep,ha]

@[simp] theorem bond_diag (i : Axis) (f : Site L → ℝ) (x : Site L) :
    bondField i f x x = 0 := by simp [bondField,jumpR]

def bondSum (hp : p ≤ K) (z : Film (Site L) K n m) (i : Axis) (f : Site L → ℝ) :=
  flow (filmD hp (bondField i f) z) univ

def modeTest (k : Site L) (e : Bool) (x : Site L) := sectionR e (wave x k)

def bondMass (hp : p ≤ K) (z : Film (Site L) K n m) :=
  scan 0 fun i k e => bondSum hp z i (modeTest k e) ^ 2

variable [NeZero K] (B : Book τ L K n m p d)

theorem disp_jump (i : Axis) (x : Port p n m) :
    disp B i x = jumpR i (B.chart.site x) (B.chart.dest x) := by
  rw [disp,filmD_site,jumpR]

variable [NeZero p] [Fintype τ]

theorem bond_const (i : Axis) :
    flow (currents (disp B) (activeFilm B) i) univ = bondSum B.slots B.z i (fun _ => 1) := by
  rw [currents,reduced_flow (off_disp B i),bondSum]
  exact sum_congr rfl fun x _ => by rw [filmD_site,bondField,mul_one,disp_jump]

variable [DecidableEq τ] {π : Reel p n m}

def smallCircuit (π : Reel p n m) :=
  compressed (B.contacts.circuit π) (B.contacts.built _) (active_contacts B π)

theorem active_dest (hf : B.chart.Follows π) (c : Toss B.Mark) (x : activeFilm B) :
    B.chart.site ((smallCircuit B π).run c x) = B.chart.dest x := by
  change B.chart.site (reduced ((B.contacts.circuit π).run c) _ x) = _
  rw [reduced_label B.chart.site _ _,Contacts.circuit_run,B.contacts.change_follows c hf]
  intro z hz
  rw [Contacts.circuit_run,B.contacts.change_follows c hf,off_movie B hz]

theorem bond_modes (hf : B.chart.Follows π) (c : Toss B.Mark) (i : Axis) (k : Site L) (e : Bool) :
    let q := currents (disp B) (activeFilm B) i
    let s := place B.chart.site (activeFilm B)
    flow (modeR (atBase s q ((smallCircuit B π).run c)) q k e) univ =
      bondSum B.slots B.z i (modeTest k e) := by
  have ho (z : Port p n m) (hz : z ∉ activeFilm B) :
      filmD B.slots (bondField i (modeTest k e)) B.z z = 0 := by
    rw [filmD_site,off_movie B hz,bond_diag]
  rw [bondSum,← reduced_flow ho]
  refine sum_congr rfl fun x _ => ?_
  simp only [modeR_mul,atBase,datum,currents,place,disp_jump,filmD_site,bondField,modeTest,
    active_dest B hf c]

theorem bond_mass (hf : B.chart.Follows π) (c : Toss B.Mark) :
    baseMass (place B.chart.site (activeFilm B)) (currents (disp B) (activeFilm B))
      ((smallCircuit B π).run c) = bondMass B.slots B.z := by
  unfold baseMass bondMass
  exact congrArg (scan (L := L) 0) (funext fun i => funext fun k => funext fun e =>
    congrArg (· ^ 2) (bond_modes B hf c i k e))

end Mott.Wind.Resolvent
