module

public import Mathlib

/-!
# One canonical three-dimensional Bose–Hubbard gas

The physical side is L, with all integer L ≥ 3.  Fix the hopping t > 0
and v = βt > 0.  The single variable g = U/t ranges over [0,∞).
Energies here are in hopping units.  All N = L³ labels range independently
over the lattice.  The sum over closing permutations divided by N! projects
onto the full symmetric sector.  There is no occupation cutoff.
-/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

abbrev Axis := Fin 3
abbrev Site (L : ℕ) := Axis → Fin L
abbrev Edge (L : ℕ) := Site L × Axis × Bool
abbrev Label (L : ℕ) := Fin (L^3)
abbrev Config (L : ℕ) := Label L → Site L
abbrev Perm (L : ℕ) := Equiv.Perm (Label L)
abbrev Event (L : ℕ) := Option (Edge L × Label L)
abbrev Word (L n : ℕ) := Fin n → Event L
abbrev History (L n : ℕ) := Perm L × Config L × Word L n

variable {L n : ℕ}

def ahead (x : Site L) (i : Axis) : Site L := Function.update x i (finRotate L (x i))
def src (e : Edge L) := if e.2.2 then e.1 else ahead e.1 e.2.1
def dst (e : Edge L) := if e.2.2 then ahead e.1 e.2.1 else e.1

def occ (x : Config L) (a : Site L) : ℕ := Fintype.card {j // x j = a}
def pairs (x : Config L) : ℝ := ∑ a, (occ x a : ℝ) * ((occ x a : ℝ) - 1) / 2
def hop (e : Edge L) : Matrix (Config L) (Config L) ℝ :=
  .of fun x y => ∑ j, if x j = src e ∧ Function.update x j (dst e) = y then 1 else 0

/-- Dimensionless Hamiltonian before symmetrization, in initial-row convention. -/
def H (L : ℕ) (g : ℝ) : Matrix (Config L) (Config L) ℝ :=
  g • diagonal pairs - ∑ e, hop e
def seam (v g : ℝ) (σ : Perm L) : ℝ :=
  ∑ x : Config L, exp (-v • H L g) x (x ∘ σ)
def Z (L : ℕ) (v g : ℝ) : ℝ := (∑ σ : Perm L, seam v g σ) / (L^3).factorial
def law (v g : ℝ) (σ : Perm L) : ℝ := seam v g σ / ((L^3).factorial * Z L v g)

def orbit (σ : Perm L) (j : Label L) := univ.filter (σ.SameCycle j)
def cycles (σ : Perm L) := univ.image (orbit σ)
def pair (σ : Perm L) : ℝ :=
  (∑ j, (((orbit σ j).erase j).card : ℝ)) / ((L^3 : ℕ) * (((L^3 : ℕ) : ℝ) - 1))
def fraction (k : ℕ) (σ : Perm L) : ℝ :=
  (∑ j, if k < (orbit σ j).card then (1 : ℝ) else 0) / (L^3 : ℕ)
def P₂ (v g : ℝ) (L : ℕ) := ∑ σ : Perm L, law v g σ * pair σ
def tail (v g : ℝ) (k L : ℕ) := ∑ σ : Perm L, law v g σ * fraction k σ

/-- The diagonal events integrate the waiting times. They carry no winding.
The positive series sums over every word length, including zero. -/
def shift (L : ℕ) (v g : ℝ) := v*g * ((L^3 : ℕ) : ℝ)^2
def rate (v g : ℝ) (x : Config L) (e : Event L) : ℝ :=
  e.elim (shift L v g - v*g * pairs x) fun p => if x p.2 = src p.1 then v else 0
def advance (x : Config L) (e : Event L) : Config L :=
  e.elim x fun p => Function.update x p.2 (dst p.1)
def weight (v g : ℝ) (x : Config L) (w : Word L n) : ℝ :=
  (List.ofFn w).foldr (fun e f y => rate v g y e * f (advance y e)) (fun _ => (1 : ℝ)) x
def mass (v g : ℝ) (h : History L n) : ℝ :=
  Real.exp (-(shift L v g)) *
    (if (List.ofFn h.2.2).foldl advance h.2.1 = h.2.1 ∘ h.1 then
      (n.factorial : ℝ)⁻¹ * weight v g h.2.1 h.2.2 else 0) / ((L^3).factorial * Z L v g)

def signStep (e : Edge L) (i : Axis) : ℤ :=
  if e.2.1 = i then (if e.2.2 then 1 else -1) else 0
def crossing (e : Event L) (i : Axis) : ℤ :=
  e.elim 0 fun p => if (p.1.1 i).val + 1 = L then signStep p.1 i else 0
def W (w : Word L n) (i : Axis) := ∑ a, crossing (w a) i
def WC (w : Word L n) (i : Axis) (C : Finset (Label L)) : ℤ :=
  ∑ j ∈ C, ∑ a, (w a).elim 0 fun p => if j = p.2 then crossing (w a) i else 0
def total (v g : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h * (W h.2.2 i : ℝ)^2
def I (v g : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h * ∑ C ∈ cycles h.1, (WC h.2.2 i C : ℝ)^2
def J (v g : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h * ∑ C ∈ cycles h.1,
    ∑ D ∈ (cycles h.1).erase C, (WC h.2.2 i C : ℝ) * WC h.2.2 i D

/-- Physical helicity modulus under a total twist in direction i, divided by t. -/
def Y (v g : ℝ) (i : Axis) (L : ℕ) := total v g i L / (v * L)

/-- Each limit at infinity runs through all natural side lengths. Only after
this limit do we take the threshold k to infinity. -/
def Yplus (v g : ℝ) (i : Axis) := limsup (Y v g i) atTop
def Pminus (v g : ℝ) := liminf (P₂ v g) atTop
def θplus (v g : ℝ) := ⨅ k : ℕ, limsup (tail v g k) atTop
def θminus (v g : ℝ) := ⨅ k : ℕ, liminf (tail v g k) atTop

def sf (v : ℝ) (i : Axis) := {g : ℝ | 0 ≤ g ∧ 0 < Yplus v g i}
def macroscopic (v : ℝ) := {g : ℝ | 0 ≤ g ∧ 0 < Pminus v g}
def infiniteCycles (v : ℝ) := {g : ℝ | 0 ≤ g ∧ 0 < θplus v g}
def normal (v : ℝ) (i : Axis) := {g : ℝ | 0 < g ∧ Yplus v g i = 0 ∧ 0 < Pminus v g}

/-- Each forward hop in direction i receives phase φ/L. -/
def twisted (L : ℕ) (g : ℝ) (i : Axis) (φ : ℝ) : Matrix (Config L) (Config L) ℂ :=
  g • diagonal (fun x => (pairs x : ℂ)) -
    ∑ e : Edge L, Complex.exp (↑(φ/L * signStep e i : ℝ) * Complex.I) •
      (hop e).map Complex.ofRealHom

def twistZ (L : ℕ) (v g : ℝ) (i : Axis) (φ : ℝ) : ℂ :=
  (∑ σ : Perm L, ∑ x : Config L, exp (-v • twisted L g i φ) x (x ∘ σ)) / (L^3).factorial

def free (L : ℕ) (v g : ℝ) (i : Axis) (φ : ℝ) :=
  -Real.log (twistZ L v g i φ).re / v

def displacement (w : Word L n) (i : Axis) (C : Finset (Label L)) : ℤ :=
  ∑ j ∈ C, ∑ a, (w a).elim 0 fun p => if j = p.2 then signStep p.1 i else 0

def separation (x y : Site L) : ℕ :=
  ∑ i, min (Nat.dist (x i).val (y i).val) (L - Nat.dist (x i).val (y i).val)

def oneBody (v g : ℝ) (a b : Site L) : ℝ :=
  let M : Matrix (Config L) (Config L) ℝ :=
    .of fun x y => ∑ j, if x j = b ∧ Function.update x j a = y then 1 else 0
  (∑ σ : Perm L, ∑ x : Config L, (exp (-v • H L g) * M) x (x ∘ σ)) /
    ((L^3).factorial * Z L v g)

end Sweep
