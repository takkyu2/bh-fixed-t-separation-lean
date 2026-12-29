module

public import Sweep.HarborRadii

/-! # All pairs of boxes with common capacity and time mesh -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Patch Spatial Spatial.Bands Viewer
open scoped Fin.NatCast
set_option exponentiation.threshold 250000000000
variable {τ : Type} {d m a p C J L M K n l k h q j t R D o e : ℕ}
  {ε δ η c T ξ σ w s r v g : ℝ} {cal : Calendar τ m d} {i : Axis}


structure Duo (cal : Calendar τ m d) (s r w : ℝ) (a : ℕ) where
  L : ℕ
  M : ℕ
  K : ℕ
  n : ℕ
  P : Trial cal s r w a L K
  Q : Trial cal s r w a M K

namespace Duo

def size (z : Duo cal s r w a) := min z.L z.M
def large (cal : Calendar τ m d) (s r w : ℝ) (a : ℕ) : Filter (Duo cal s r w a) :=
  comap size atTop

theorem size_top : Tendsto size (large cal s r w a) atTop := tendsto_comap
theorem left_top : Tendsto Duo.L (large cal s r w a) atTop :=
  tendsto_atTop_mono (fun _ => min_le_left _ _) size_top
theorem right_top : Tendsto Duo.M (large cal s r w a) atTop :=
  tendsto_atTop_mono (fun _ => min_le_right _ _) size_top

instance (z : Duo cal s r w a) : NeZero z.L := ⟨by have := z.P.side; omega⟩
instance (z : Duo cal s r w a) : NeZero z.M := ⟨by have := z.Q.side; omega⟩
instance (z : Duo cal s r w a) : NeZero z.K := ⟨by have := z.P.two; omega⟩

variable [Fintype τ] [DecidableEq τ]

def grade (i : Axis) (J : ℕ) (η : ℝ) (o : ℕ) (z : Duo cal s r w a) :=
  z.P.combined z.Q z.n i J η o

def close (p C J : ℕ) (v g : ℝ) (i : Axis) (ξ : ℝ) (z : Duo cal s r w a) :=
  z.P.audited p C J v g z.n i → z.Q.audited p C J v g z.n i →
    |Sweep.I v g i z.L/z.L - Sweep.I v g i z.M/z.M| < ξ

end Duo

end Mott.Scene.Trial
