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
def I2 (v g : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h * (∑ C ∈ cycles h.1, (WC h.2.2 i C : ℝ)^2)^2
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

/-- The two signs occur on the same history. Every winding cycle must
contain at least L/d particles per turn. No conditioning of the law. -/
def balanced (d : ℝ) (i : Axis) (h : History L n) : Prop :=
  W h.2.2 i = 0 ∧
  (∀ A ∈ cycles h.1, (L:ℝ)*|(WC h.2.2 i A:ℝ)| ≤ d * A.card) ∧
  (∃ A ∈ cycles h.1, 0 < WC h.2.2 i A) ∧ (∃ A ∈ cycles h.1, WC h.2.2 i A < 0)

def balanceProb (v g d : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h * (if balanced d i h then (1:ℝ) else 0)

def retained (v g d : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h * (if balanced d i h then
    ∑ A ∈ cycles h.1, (WC h.2.2 i A:ℝ)^2 else 0)

def shortI (v g d : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h *
    ∑ A ∈ cycles h.1, if d * A.card < (L:ℝ) then (WC h.2.2 i A:ℝ)^2 else 0

/-- The excitation density of one length j+1 at the free endpoint. -/
def idealTerm (v : ℝ) (j : ℕ) :=
  ((∫ x in (0:ℝ)..(((2:ℕ):ℝ)*Real.pi), Real.exp (-(v*((j:ℝ)+1)) * (((2:ℕ):ℝ)*(1-Real.cos x)))) /
    (((2:ℕ):ℝ)*Real.pi))^3

def idealMass (v : ℝ) := 1 - ∑' j : ℕ, idealTerm v j

/-- Length and winding are tested on the very same exchange cycle. -/
def selected (ρ q : ℝ) (i : Axis) (h : History L n) (A : Finset (Label L)) :=
  ρ * ((L^3:ℕ):ℝ) ≤ A.card ∧ q ≤ (WC h.2.2 i A:ℝ)^2

def macroPart (ρ q : ℝ) (i : Axis) (h : History L n) :=
  ∑ A ∈ cycles h.1, if selected ρ q i h A then (WC h.2.2 i A:ℝ)^2 else 0

def macroI (v g ρ : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h * macroPart ρ 0 i h

def macroKept (v g d ρ q : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h *
    (if balanced d i h then macroPart ρ q i h else 0)

def macroProb (v g d ρ q : ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h *
    (if balanced d i h ∧ ∃ A ∈ cycles h.1, selected ρ q i h A then (1:ℝ) else 0)

open MeasureTheory

theorem canonical (L : ℕ) {v g : ℝ} (hv : 0 < v) (hg : 0 ≤ g) :
    Fintype.card (Site L) = L^3 ∧
    (∀ x : Config L, ∑ a, occ x a = L^3) ∧
    (∀ a : Site L, ∃ x : Config L, occ x a = L^3) ∧
    0 < Z L v g ∧ (∀ σ : Perm L, 0 ≤ law v g σ) ∧
    (∑ σ : Perm L, law v g σ) = 1 ∧
    (∀ n (h : History L n), 0 ≤ mass v g h) ∧
    HasSum (fun n => ∑ h : History L n, mass v g h) 1 ∧
    (∀ σ : Perm L, HasSum (fun n => ∑ x : Config L, ∑ w : Word L n, mass v g (σ,x,w))
      (law v g σ)) ∧ Summable (fun n => ∑ h : History L n, mass v g h * 4^n) := by sorry

theorem response {L : ℕ} (hL : 3 ≤ L) {v g : ℝ} (hv : 0 < v) (hg : 0 ≤ g) (i : Axis) :
    (∀ n (h : History L n), mass v g h ≠ 0 →
      (∀ A ∈ cycles h.1, displacement h.2.2 i A = L * WC h.2.2 i A) ∧
      (∑ A ∈ cycles h.1, WC h.2.2 i A) = W h.2.2 i) ∧
    (∀ φ : ℝ, HasSum (fun n => ∑ h : History L n, mass v g h * Real.cos (φ * W h.2.2 i))
      ((twistZ L v g i φ).re / Z L v g)) ∧
    I v g i L + J v g i L = total v g i L ∧
    HasDerivAt (free L v g i) 0 0 ∧
    HasDerivAt (deriv (free L v g i)) (total v g i L / v) 0 ∧
    Y v g i L = (L:ℝ)^2 * deriv (deriv (free L v g i)) 0 / (L:ℝ)^3 := by sorry

theorem exchange_mass {v g : ℝ} (hv : 0 < v) (hg : 0 ≤ g) :
    (∀ L : ℕ, 3 ≤ L → ∑ k ∈ range (L^3), tail v g k L =
      1 + (((L^3:ℕ):ℝ)-1) * P₂ v g L) ∧
    (∀ k L : ℕ, 3 ≤ L → P₂ v g L ≤ tail v g k L + (k:ℝ)/((L^3:ℕ):ℝ)) ∧
    Tendsto (fun k => liminf (tail v g k) atTop) atTop (𝓝 (θminus v g)) ∧
    Tendsto (fun k => limsup (tail v g k) atTop) atTop (𝓝 (θplus v g)) ∧
    Pminus v g ≤ θminus v g ∧ θminus v g ≤ θplus v g ∧
    limsup (P₂ v g) atTop ≤ θplus v g := by sorry

theorem weak_phase {v g : ℝ} (hv : 2^45 ≤ v) (hg : g ∈ Set.Icc (1/2^27) (1/2^26)) (i : Axis) :
    (∀ L : ℕ, 3 ≤ L → 161/100 ≤ Y v g i L ∧ Y v g i L ≤ 2) ∧
    161/100 ≤ liminf (Y v g i) atTop ∧ g ∈ sf v i := by sorry

theorem strong_phase :
    (∀ v ≥ (1:ℝ), ∀ g ≥ (10:ℝ)^19,
      (∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L →
        (∀ x y : Site L, |oneBody v g x y| ≤ A * Real.exp (-c * (separation x y:ℝ))) ∧
        ∀ i, 0 ≤ Y v g i L ∧ Y v g i L ≤ A * Real.exp (-c * L)) ∧
      ∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
    ∃ v₀ C A : ℝ, 2^45 ≤ v₀ ∧ 0 < C ∧ 0 < A ∧ ∀ v ≥ v₀,
      (∀ g ≥ 384*v,
        (∀ L : ℕ, 3 ≤ L → (∀ k, tail v g k L ≤ C * Real.exp (-(k:ℝ)/4)) ∧
          P₂ v g L ≤ 5*C/((L^3:ℕ):ℝ)) ∧
        θplus v g = 0 ∧ θminus v g = 0 ∧ Tendsto (P₂ v g) atTop (𝓝 0) ∧
        ∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
      ∀ g ≥ 480*v, ∀ L : ℕ, 3 ≤ L → ∀ i,
        0 ≤ I v g i L ∧ 0 ≤ total v g i L ∧
        I v g i L + total v g i L ≤ A * Real.exp (-(L:ℝ)/40) := by sorry

theorem logarithmic :
    ∃ v₀ A c d : ℝ, 2^45 ≤ v₀ ∧ 0 < A ∧ 0 < c ∧ 0 < d ∧
      ∀ v ≥ v₀, ∀ g ≥ 2*v/Real.log (9/7),
        (∀ L : ℕ, 3 ≤ L → (∀ k, tail v g k L ≤ A * Real.exp (-c*k)) ∧
          P₂ v g L ≤ (A/(1-Real.exp (-c)))/((L^3:ℕ):ℝ)) ∧
        θplus v g = 0 ∧ θminus v g = 0 ∧ Tendsto (P₂ v g) atTop (𝓝 0) ∧
        (∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 19 ≤ L → ∀ i,
          0 ≤ I v g i L ∧ 0 ≤ total v g i L ∧
          I v g i L + total v g i L ≤ C * Real.exp (-d * L) := by sorry

theorem three_phases :
    ∃ σ G v₀ p A c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 2^45 ≤ v₀ ∧ 0 < p ∧ 0 < A ∧ 0 < c ∧
      ∀ v ≥ v₀, 2*G ≤ 2*v/σ ∧
        (∀ i, 1/2^26 ≤ sSup (sf v i) ∧ sSup (sf v i) ≤ 10^19 ∧ G < 2*v/σ ∧
          2*v/σ ≤ sSup (macroscopic v) ∧ sSup (macroscopic v) ≤ sSup (infiniteCycles v) ∧
          sSup (infiniteCycles v) ≤ 2*v/Real.log (9/7) ∧
          ∀ t : ℝ, 0 < t → t * sSup (sf v i) < t * sSup (macroscopic v)) ∧
        (∀ g ∈ Set.Icc (1/2^27) (1/2^26), ∀ i, 161/100 ≤ liminf (Y v g i) atTop) ∧
        (∀ g ≥ G, ∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
        (∀ g ∈ Set.Icc G (2*v/σ),
          p ≤ Pminus v g ∧ 31/32 ≤ θminus v g ∧ 31/32 ≤ θplus v g ∧
          (∀ᶠ L : ℕ in atTop, p ≤ P₂ v g L ∧ 31/32 ≤ tail v g (L^2) L) ∧
          ∀ i, g ∈ normal v i ∧ Tendsto (Y v g i) atTop (𝓝 0)) ∧
        ∀ g ≥ 2*v/Real.log (9/7), θminus v g = 0 ∧ θplus v g = 0 ∧
          Tendsto (P₂ v g) atTop (𝓝 0) ∧ (∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
          ∀ L : ℕ, 3 ≤ L → ∀ k, tail v g k L ≤ A * Real.exp (-c*k) := by sorry

theorem individual_winding :
    ∃ σ G p c A : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < p ∧ 0 < c ∧ 0 < A ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        p ≤ Pminus v g ∧ 31/32 ≤ θminus v g ∧ 31/32 ≤ θplus v g ∧
        (∀ᶠ L : ℕ in atTop, p ≤ P₂ v g L ∧ 31/32 ≤ tail v g (L^2) L ∧
          ∀ i, c*(2*v/g) ≤ I v g i L / L ∧ J v g i L / L ≤ -(c*(2*v/g)) ∧
            4*c/g ≤ (I v g i L - J v g i L) / (v*L) ∧
            0 ≤ total v g i L ∧ total v g i L ≤ A * Real.exp (-(L:ℝ))) ∧
        ∀ i, g ∈ normal v i ∧ Tendsto (Y v g i) atTop (𝓝 0) ∧
          Tendsto (fun L : ℕ => J v g i L / I v g i L) atTop (𝓝 (-1)) := by sorry

theorem finite_cycles {v g : ℝ} (hv : 0 ≤ v) (hg : 0 ≤ g) :
    let x := 1/(1+Real.exp (2*(v*g)+6*v))
    (∀ L : ℕ, 3 ≤ L → tail v g 1 L ≤ 1-x) ∧ θplus v g ≤ 1-x ∧ 1-x < 1 := by sorry

theorem short_winding {v g : ℝ} (hv : 0 < v) (hg : 0 ≤ g) :
    let d := 2*(v*g)+6*(v * Real.exp 3)
    0 < d ∧ ∀ᶠ L : ℕ in atTop, ∀ i, 0 ≤ shortI v g d i L ∧
      shortI v g d i L ≤ Real.exp (-(L:ℝ)/2) ∧
      I v g i L ≤ (d * (L:ℝ)^2)^2 + Real.exp (-(L:ℝ)/2) := by sorry

theorem opposite_winding :
    ∃ σ G c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        let d := 2*(v*g)+6*(v * Real.exp 3)
        ∀ᶠ L : ℕ in atTop, ∀ i,
          c*(2*v/g) ≤ retained v g d i L / L ∧
          c*(2*v/g)/(d^2 * (L:ℝ)^3) ≤ balanceProb v g d i L ∧
          0 ≤ I v g i L - retained v g d i L ∧
          I v g i L - retained v g d i L ≤ Real.exp (-(L:ℝ)/2) := by sorry

theorem fixed_temperature :
    ∃ S v₀ : ℝ, 2048 ≤ S ∧ 2^45 ≤ v₀ ∧
      ∀ v ≥ v₀, ∀ i : Axis,
        1/2^26 ≤ sSup (sf v i) ∧ sSup (sf v i) ≤ 10^19 ∧ 10^19 < 2*v/S ∧
        2*v/S ∈ normal v i ∧ 2*v/S ≤ sSup (macroscopic v) ∧
        sSup (macroscopic v) ≤ sSup (infiniteCycles v) ∧ sSup (infiniteCycles v) ≤ 2*v/Real.log (9/7) ∧
        ∀ t : ℝ, 0 < t → t * sSup (sf v i) < t * sSup (macroscopic v) := by sorry

theorem normal_intervals :
    ∃ S G A : ℝ, 2048 ≤ S ∧ 1 ≤ G ∧ 0 < A ∧
      (∀ i, (∀ v, MeasurableSet (normal v i)) ∧
        Tendsto (fun v => volume.real (normal v i ∩ Set.Icc 0 (2*v/S)) / (2*v/S))
          atTop (𝓝 1)) ∧
      ∀ B ≥ S, ∃ v₀ c p : ℝ, 2^45 ≤ v₀ ∧ 0 < c ∧ 0 < p ∧
        ∀ v ≥ v₀, 2*G ≤ 2*v/B ∧ ∀ g ∈ Set.Icc (2*v/B) (2*v/S),
          p ≤ Pminus v g ∧ 31/32 ≤ θminus v g ∧ 31/32 ≤ θplus v g ∧
          (∀ᶠ L : ℕ in atTop, 31/32 ≤ tail v g (L^2) L ∧
            ∀ i, c*(2*v/g) ≤ I v g i L / L ∧ J v g i L / L ≤ -(c*(2*v/g)/2) ∧
              0 ≤ total v g i L ∧ total v g i L ≤ A * Real.exp (-(L:ℝ))) ∧
          ∀ i, g ∈ normal v i ∧ Tendsto (Y v g i) atTop (𝓝 0) ∧
            Tendsto (fun L : ℕ => J v g i L / I v g i L) atTop (𝓝 (-1)) := by sorry

theorem common_mass :
    ∃ σ G v₀ : ℝ, 2048 ≤ σ ∧ 1 ≤ G ∧ 2^45 ≤ v₀ ∧
      (∀ᶠ L : ℕ in atTop, ∀ v ≥ v₀, ∀ g ∈ Set.Icc G (2*v/σ), 31/32 ≤ tail v g (L^2) L) ∧
      ∀ v ≥ v₀, 2*G ≤ 2*v/σ ∧ ∀ g ∈ Set.Icc G (2*v/σ),
        31/32 ≤ θminus v g ∧ 31/32 ≤ θplus v g ∧
        ∀ i, Yplus v g i = 0 ∧ Tendsto (Y v g i) atTop (𝓝 0) := by sorry

theorem logarithmic_mass :
    ∃ (σ G v₀ : ℝ) (A : ℕ), 2048 ≤ σ ∧ 1 ≤ G ∧ 2^45 ≤ v₀ ∧ 0 < A ∧
      (∀ v ≥ v₀, 2*G ≤ 2*v/σ) ∧
      ∀ᶠ L : ℕ in atTop, ∀ v ≥ v₀, ∀ g ∈ Set.Icc G (2*v/σ),
        let d := A * (Nat.log 2 L + 1)
        31/32 ≤ tail v g (L^3 / d) L ∧ 31 / (64 * (d:ℝ)) ≤ P₂ v g L := by sorry

theorem cooling (i : Axis) :
    Tendsto (fun v => sSup (macroscopic v) / sSup (sf v i)) atTop atTop := by sorry

theorem ideal_endpoint {v : ℝ} (hv : 2^45 ≤ v) :
    Summable (idealTerm v) ∧ 31/32 ≤ idealMass v ∧ idealMass v < 1 ∧
    θminus v 0 = idealMass v ∧ θplus v 0 = idealMass v ∧
    (∀ k, Tendsto (tail v 0 k) atTop (𝓝 (1 - ∑ j ∈ range k, idealTerm v j))) ∧
    (∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      Tendsto (fun L => (k L:ℝ) / ((L^3:ℕ):ℝ)) atTop (𝓝 0) →
      Tendsto (fun L => tail v 0 (k L) L) atTop (𝓝 (idealMass v))) ∧
    Tendsto (fun L : ℕ => tail v 0 (L^2) L) atTop (𝓝 (idealMass v)) ∧
    Tendsto (P₂ v 0) atTop (𝓝 (idealMass v ^ 2 / 2)) ∧ 0 ∈ macroscopic v ∧
    ∀ i, 0 ∈ sf v i ∧ Tendsto (Y v 0 i) atTop (𝓝 (2 * idealMass v)) ∧
      (∀ L, J v 0 i L = 0 ∧ I v 0 i L = total v 0 i L) ∧
      Tendsto (fun L : ℕ => I v 0 i L / L) atTop (𝓝 (2*v*idealMass v)) := by sorry

theorem macroscopic_winding :
    ∃ σ G c ρ : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧ 0 < ρ ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        let s := 2*v/g
        let d := 2*(v*g)+6*(v * Real.exp 3)
        ∀ᶠ L : ℕ in atTop, ∀ i,
          let q := c*s*L*ρ
          3*c*s ≤ macroI v g ρ i L / L ∧
          c*s ≤ macroKept v g d ρ q i L / L ∧
          c*s/(d^2 * (L:ℝ)^3) ≤ macroProb v g d ρ q i L := by sorry

theorem winding_probability :
    ∃ S : ℝ, 2048 ≤ S ∧ ∀ B ≥ S, ∃ v₀ ρ c p : ℝ,
      2^45 ≤ v₀ ∧ 0 < ρ ∧ 0 < c ∧ 0 < p ∧
      (∀ v ≥ v₀, 10^19 ≤ 2*v/B) ∧
      ∀ᶠ L : ℕ in atTop, ∀ v ≥ v₀, ∀ g ∈ Set.Icc (2*v/B) (2*v/S),
        let d := 2*(v*g)+6*(v * Real.exp 3)
        ∀ i, p ≤ macroProb v g d ρ (c*(2*v/g)*L) i L := by sorry

theorem ordinary_mass {v g : ℝ} (hv : 1 ≤ v) (hg : 10^19 ≤ g) :
    (∃ f : ℕ → ℝ, (∀ k, Tendsto (tail v g k) atTop (𝓝 (f k))) ∧
      Tendsto f atTop (𝓝 (θminus v g))) ∧ θminus v g = θplus v g := by sorry

theorem moving_cutoff :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        Tendsto (fun L => tail v g (L^2) L) atTop (𝓝 (θminus v g)) ∧
        ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
          (∃ p : ℕ, 0 < p ∧ ∀ᶠ L : ℕ in atTop, (k L)^p * L ≤ (L^3)^p) →
          Tendsto (fun L => tail v g (k L) L) atTop (𝓝 (θminus v g)) := by sorry

theorem strong_concentration {v g : ℝ} (hv : 1 ≤ v) (hg : 10^19 ≤ g) :
    limsup (P₂ v g) atTop ≤ (θminus v g)^2 ∧
    ∀ k : ℕ, Tendsto (fun L => ∑ π : Perm L, law v g π * (fraction k π - tail v g k L)^2)
      atTop (𝓝 0) := by sorry

theorem moving_concentration :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        (∀ p : ℝ, 0 < p →
          Tendsto (fun L => ∑ π : Perm L, law v g π * |fraction (L^2) π - θminus v g|^p)
            atTop (𝓝 0)) ∧
        ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
          (∃ q : ℕ, 0 < q ∧ ∀ᶠ L : ℕ in atTop, (k L)^q * L ≤ (L^3)^q) →
          ∀ p : ℝ, 0 < p →
            Tendsto (fun L => ∑ π : Perm L, law v g π * |fraction (k L) π - θminus v g|^p)
              atTop (𝓝 0) := by sorry

theorem pair_half_bound :
    ∃ σ G p : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < p ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        p ≤ Pminus v g ∧ limsup (P₂ v g) atTop ≤ (θminus v g)^2/2 := by sorry

theorem pair_limit :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        961/2048 ≤ Pminus v g ∧
        Tendsto (P₂ v g) atTop (𝓝 ((θminus v g)^2/2)) := by sorry

/-- The next sample after each mark, with a complete turn allowed. -/
def follows {r : ℕ} (σ : Perm L) (X : Fin r → Label L) (τ : Equiv.Perm (Fin r)) :=
  ∀ i, ∃ k : ℕ, (σ^(k+1)) (X i) = X (τ i) ∧
    ∀ m : ℕ, 0 < m → m ≤ k → ∀ j, (σ^m) (X i) ≠ X j

/-- Independent uniform real labels, discarding collisions and short cycles. -/
def reading {r : ℕ} (τ : Equiv.Perm (Fin r)) (σ : Perm L) :=
  (∑ X : Fin r → Label L,
    if Function.Injective X ∧ (∀ i, L^2 < (orbit σ (X i)).card) ∧ follows σ X τ
      then (1:ℝ) else 0) / ((L^3:ℕ):ℝ)^r

def nextLaw (v g : ℝ) {r : ℕ} (τ : Equiv.Perm (Fin r)) (L : ℕ) :=
  ∑ σ : Perm L, law v g σ * reading τ σ

theorem successor_limit :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        ∀ r : ℕ, ∀ τ : Equiv.Perm (Fin r),
          Tendsto (nextLaw v g τ) atTop (𝓝 ((θminus v g)^r / r.factorial)) := by sorry

end Sweep

open MeasureTheory
namespace PD3

/- Definitions adapted from interchange-pd3-lean (PD3/Sticks.lean), Apache-2.0. -/
/-- Independent uniform fractions on [0,1]. -/
abbrev Sticks := ℕ → unitInterval
def sticks : Measure Sticks := Measure.infinitePi fun _ => volume

def remainder (u : Sticks) (j : ℕ) : ℝ :=
  ∏ k ∈ range j, (1 - (u k:ℝ))

def piece (u : Sticks) (j : ℕ) : ℝ := remainder u j * (u j:ℝ)

def stickKey (w : ℕ → ℝ) (j : ℕ) : ℝ ×ₗ ℕᵒᵈ :=
  toLex (w j, OrderDual.toDual j)

/-- Only positive pieces are ranked. A smaller index wins a tie. -/
def atRank (w : ℕ → ℝ) (i j : ℕ) :=
  0 < w j ∧ ∃ T : Finset ℕ, T.card = i ∧ ∀ k, k ∈ T ↔ stickKey w j < stickKey w k

def descending (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑' j, if atRank w i j then w j else 0

def pd (u : Sticks) := descending (piece u)


/-- A total map. The theorem verifies membership separately for both sequences. -/
def pack (p : ℝ) (x : ℕ → ℝ) : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) :=
  if h : Memℓp x (ENNReal.ofReal p) then ⟨x,h⟩ else 0

end PD3

namespace Sweep
variable {L : ℕ}

/-- One atom per cycle, placed at its smallest label. -/
def representative (σ : Perm L) (i : Label L) := ∀ j ∈ orbit σ i, i ≤ j

def atom (σ : Perm L) (j : ℕ) : ℝ :=
  if h : j < L^3 then
    if representative σ ⟨j,h⟩ then ((orbit σ ⟨j,h⟩).card : ℝ) / (L^3 : ℕ) else 0
  else 0

def ranked (σ : Perm L) := PD3.descending (atom σ)

/-- Weak convergence in the norm topology for a given real exponent p > 1. -/
def RankLimit (v g p : ℝ) (hp : 1 < p) : Prop :=
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  ∀ φ : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) → ℝ, Continuous φ →
    Integrable (fun u => φ (PD3.pack p (fun i => θminus v g * PD3.pd u i))) PD3.sticks ∧
    Tendsto (fun L => ∑ σ : Perm L, law v g σ * φ (PD3.pack p (ranked σ))) atTop
      (𝓝 (∫ u, φ (PD3.pack p (fun i => θminus v g * PD3.pd u i)) ∂PD3.sticks))

theorem ranked_limit :
    (∀ L : ℕ, 0 < L → ∀ π : Perm L, Antitone (ranked π) ∧
      (∀ i, 0 ≤ ranked π i) ∧ HasSum (ranked π) 1) ∧
    (∀ᵐ u ∂PD3.sticks, HasSum (PD3.pd u) 1) ∧
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        ∀ p : ℝ, ∀ hp : 1 < p,
          (∀ L : ℕ, ∀ π : Perm L, Memℓp (ranked π) (ENNReal.ofReal p)) ∧
          (∀ u : PD3.Sticks, Memℓp (fun i => θminus v g * PD3.pd u i) (ENNReal.ofReal p)) ∧
          RankLimit v g p hp := by sorry


/-- Restrict a positive set to points possessing an ordinary limit. -/
def positiveLimit (F : ℝ → ℕ → ℝ) :=
  {g : ℝ | 0 ≤ g ∧ ∃ a : ℝ, 0 < a ∧ Tendsto (F g) atTop (𝓝 a)}

def ordinaryCycles (v : ℝ) :=
  {g : ℝ | 0 ≤ g ∧ ∃ a : ℝ, 0 < a ∧ ∃ f : ℕ → ℝ,
    (∀ k, Tendsto (tail v g k) atTop (𝓝 (f k))) ∧ Tendsto f atTop (𝓝 a)}

theorem ordinary_separation :
    ∃ σ G v₀ c A B b d : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 2^45 ≤ v₀ ∧
      0 < c ∧ 0 < A ∧ 0 < B ∧ 0 < b ∧ 0 < d ∧
      ∀ v ≥ v₀, 2*G ≤ 2*v/σ ∧
        (∀ i, 1/2^26 ≤ sSup (sf v i) ∧ 0 ≤ sSup (positiveLimit (fun g => Y v g i)) ∧
          sSup (positiveLimit (fun g => Y v g i)) ≤ sSup (sf v i) ∧
          sSup (sf v i) ≤ 10^19 ∧ G < 2*v/σ ∧
          2*v/σ ≤ sSup (positiveLimit (P₂ v)) ∧
          sSup (positiveLimit (P₂ v)) ≤ sSup (macroscopic v) ∧
          sSup (macroscopic v) ≤ sSup (ordinaryCycles v) ∧
          sSup (ordinaryCycles v) = sSup (infiniteCycles v) ∧
          sSup (infiniteCycles v) ≤ 2*v/Real.log (9/7) ∧
          ∀ t : ℝ, 0 < t → t * sSup (sf v i) < t * sSup (positiveLimit (P₂ v))) ∧
        (∀ g ∈ Set.Icc (2^18/v) (1/2^26), ∀ i, 161/100 ≤ liminf (Y v g i) atTop) ∧
        (∀ g ≥ G,
          (∃ f : ℕ → ℝ, (∀ k, Tendsto (tail v g k) atTop (𝓝 (f k))) ∧
            Tendsto f atTop (𝓝 (θminus v g))) ∧ θminus v g = θplus v g ∧
            ∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
        (∀ g ∈ Set.Icc G (2*v/σ),
          31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
          Tendsto (P₂ v g) atTop (𝓝 ((θminus v g)^2/2)) ∧ 961/2048 ≤ Pminus v g ∧
          (∀ p : ℝ, 0 < p →
            Tendsto (fun L => ∑ π : Perm L, law v g π * |fraction (L^2) π - θminus v g|^p)
              atTop (𝓝 0)) ∧
          (∀ p : ℝ, ∀ hp : 1 < p, RankLimit v g p hp) ∧
          (∀ᶠ L : ℕ in atTop, ∀ i, c*(2*v/g) ≤ I v g i L / L ∧
            J v g i L / L ≤ -(c*(2*v/g)) ∧ 4*c/g ≤ (I v g i L - J v g i L) / (v*L) ∧
            0 ≤ total v g i L ∧ total v g i L ≤ A * Real.exp (-(L:ℝ))) ∧
          ∀ i, g ∈ normal v i ∧ Tendsto (Y v g i) atTop (𝓝 0) ∧
            Tendsto (fun L : ℕ => J v g i L / I v g i L) atTop (𝓝 (-1))) ∧
        ∀ g ≥ 2*v/Real.log (9/7), θminus v g = 0 ∧ θplus v g = 0 ∧
          Tendsto (P₂ v g) atTop (𝓝 0) ∧ (∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
          (∀ L : ℕ, 3 ≤ L → (∀ k, tail v g k L ≤ B * Real.exp (-b*k)) ∧
            P₂ v g L ≤ (B/(1-Real.exp (-b)))/((L^3:ℕ):ℝ)) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 19 ≤ L → ∀ i,
            0 ≤ I v g i L ∧ 0 ≤ total v g i L ∧
            I v g i L + total v g i L ≤ C * Real.exp (-d * L) := by sorry

theorem leg_moment (L : ℕ) {v g : ℝ} (hv : 0 ≤ v) (hg : 0 ≤ g) (i : Label L) :
    ∃ x : ℝ, HasSum (fun n => ∑ h : History L n, mass v g h *
      Real.exp (3 * ∑ a, (h.2.2 a).elim (0:ℝ) fun p =>
        if p.2 ∈ ({i} : Finset (Label L)) then 1 else 0)) x ∧
      x ≤ 2 * Real.exp (2*(v*g) + 6*(v * Real.exp 3)) := by sorry

theorem subballistic_winding :
    ∃ σ G c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∀ i : Axis,
        (∀ᶠ L : ℕ in atTop, c * (2*v/g) ≤ I v g i L / L) ∧
        Tendsto (fun L : ℕ => I v g i L / (L:ℝ)^4) atTop (𝓝 0) ∧
        Tendsto (fun L : ℕ => J v g i L / (L:ℝ)^4) atTop (𝓝 0) := by sorry

theorem cycle_length_law :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        (∀ φ : ℝ → ℝ, Continuous φ →
          Tendsto (fun L => ∑ π : Perm L, law v g π *
            ∑ C ∈ cycles π, ((C.card:ℝ)/(L^3:ℕ)) * φ ((C.card:ℝ)/(L^3:ℕ))) atTop
              (𝓝 ((1-θminus v g) * φ 0 + ∫ x in (0:ℝ)..θminus v g, φ x))) ∧
        (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ L ≥ M, ∀ k ≥ M,
          |tail v g k L - max (θminus v g - (k:ℝ)/(L^3:ℕ)) 0| < ε) ∧
        (∀ k : ℕ → ℕ, Tendsto k atTop atTop →
          Tendsto (fun L => (k L:ℝ)/(L^3:ℕ)) atTop (𝓝 0) →
            Tendsto (fun L => tail v g (k L) L) atTop (𝓝 (θminus v g)) ∧
            ∀ p : ℝ, 0 < p →
              Tendsto (fun L => ∑ π : Perm L, law v g π * |fraction (k L) π - θminus v g|^p)
                atTop (𝓝 0)) ∧
        ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ θminus v g →
          Tendsto (fun L => ∑ π : Perm L, law v g π *
            ∑ C ∈ cycles π, if (C.card:ℝ)/(L^3:ℕ) ∈ Set.Ioc a b then (1:ℝ) else 0)
            atTop (𝓝 (Real.log (b/a))) := by sorry

theorem nonanalytic_edges :
    ∃ v₀ : ℝ, 2^45 ≤ v₀ ∧ ∀ v ≥ v₀, ∀ i : Axis,
      sSup (sf v i) < sSup (macroscopic v) ∧
      sSup (macroscopic v) ≤ sSup (infiniteCycles v) ∧
      ¬ AnalyticAt ℝ (fun g => Yplus v g i) (sSup (sf v i)) ∧
      ¬ AnalyticAt ℝ (Pminus v) (sSup (macroscopic v)) ∧
      ¬ AnalyticAt ℝ (θplus v) (sSup (infiniteCycles v)) := by sorry

theorem current_bound (L : ℕ) [NeZero L] {v g : ℝ} (hv : 0 ≤ v) (hg : 0 ≤ g)
    (q : Event L → ℝ) (hz : q none = 0)
    (ho : ∀ x i j, q (some ((x,i,false),j)) = -q (some ((x,i,true),j))) :
    (∃ m : ℝ, HasSum (fun n => ∑ h : History L n, mass v g h * (∑ a, q (h.2.2 a)) ^ 2) m ∧
      m ≤ v / ((L^3:ℕ):ℝ) * ∑ e, ∑ j, q (some (e,j)) ^ 2) ∧
    ∀ S : Subgroup (Perm L), ∃ m : ℝ,
      HasSum (fun n => ∑ r : S, ∑ x : Config L, ∑ w : Word L n,
        mass v g (r.val,x,w) * (∑ a, q (w a)) ^ 2) m ∧
      m ≤ v / ((L^3:ℕ):ℝ) * (∑ e, ∑ j, q (some (e,j)) ^ 2) * ∑ r : S, law v g r.val := by sorry

theorem current_laplace {v g : ℝ} (hv : 1 ≤ v) (hg : 10^19 ≤ g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ z : Edge L → ℝ,
      (∀ x i, z (x,i,false) = -z (x,i,true)) → v * ∑ e, z e ^ 2 ≤ 1 →
      ∃ m : ℝ, HasSum (fun n => ∑ h : History L n, mass v g h *
        Real.exp (∑ a, (h.2.2 a).elim 0 fun p => z p.1)) m ∧
          m ≤ Real.exp (C * (v * ∑ e, z e ^ 2)) := by sorry

theorem winding_exponent :
    ∃ σ G c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ a : ℕ,
        (∀ᶠ L : ℕ in atTop, ∀ i, c*(2*v/g) ≤ -J v g i L / L ∧
          -J v g i L / L ≤ I v g i L / L ∧ I v g i L / L ≤ (Nat.log 2 L:ℝ)^a) ∧
        ∀ i : Axis,
          Tendsto (fun L : ℕ => Real.log (I v g i L) / Real.log L) atTop (𝓝 1) ∧
          Tendsto (fun L : ℕ => Real.log (-J v g i L) / Real.log L) atTop (𝓝 1) ∧
          ∀ δ : ℝ, 0 < δ →
            Tendsto (fun L : ℕ => I v g i L / (L:ℝ)^(1+δ)) atTop (𝓝 0) ∧
            Tendsto (fun L : ℕ => J v g i L / (L:ℝ)^(1+δ)) atTop (𝓝 0) := by sorry

theorem winding_square :
    ∃ σ G c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ a : ℕ,
        (∀ᶠ L : ℕ in atTop, ∀ i, (c*(2*v/g)*L)^2 ≤ I v g i L ^ 2 ∧
          I v g i L ^ 2 ≤ I2 v g i L ∧ I2 v g i L ≤ (L:ℝ)^2 * (Nat.log 2 L:ℝ)^a) ∧
        ∀ i : Axis, Tendsto (fun L : ℕ => Real.log (I2 v g i L) / Real.log L) atTop (𝓝 2) := by sorry

theorem winding_localization :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ a : ℕ,
        (∀ᶠ L : ℕ in atTop, ∀ ρ ≥ (0:ℝ), ∀ i,
          0 ≤ (I v g i L - macroI v g ρ i L) / L ∧
          (I v g i L - macroI v g ρ i L) / L ≤ (Nat.log 2 L:ℝ)^a * ((Real.sqrt L)⁻¹ + ρ)) ∧
        ∀ ρ : ℕ → ℝ, (∀ᶠ L in atTop, 0 ≤ ρ L) →
          Tendsto (fun L : ℕ => (Nat.log 2 L:ℝ)^a * ρ L) atTop (𝓝 0) → ∀ i,
          Tendsto (fun L : ℕ => (I v g i L - macroI v g (ρ L) i L) / L) atTop (𝓝 0) ∧
          Tendsto (fun L : ℕ => macroI v g (ρ L) i L / I v g i L) atTop (𝓝 1) := by sorry

theorem winding_linear :
    ∃ σ G c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ A : ℝ, 0 < A ∧
        ∀ᶠ L : ℕ in atTop, ∀ i : Axis, c*(2*v/g) ≤ -J v g i L / L ∧
          -J v g i L / L ≤ I v g i L / L ∧ I v g i L / L ≤ A := by sorry

theorem winding_limit :
    ∃ σ G c A : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧ 0 < A ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ κ : ℝ, 0 < κ ∧
        c*(2*v/g) ≤ κ ∧ 4*c/g ≤ 2*κ/v ∧
        (∀ᶠ L : ℕ in atTop, ∀ i, 0 ≤ total v g i L ∧ total v g i L ≤ A * Real.exp (-(L:ℝ))) ∧
        ∀ i : Axis, Tendsto (fun L : ℕ => I v g i L / L) atTop (𝓝 κ) ∧
          Tendsto (fun L : ℕ => J v g i L / L) atTop (𝓝 (-κ)) ∧
          Tendsto (fun L : ℕ => (I v g i L - J v g i L) / (v*L)) atTop (𝓝 (2*κ/v)) ∧
          Tendsto (Y v g i) atTop (𝓝 0) := by sorry

end Sweep
