module

public import Sweep.BeadScale
public import Sweep.TicketPoint
public import Sweep.MacroBridge
public import Sweep.LengthResult

/-! # Physical squared winding tested against a function of the exchange fraction -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Grains
set_option synthInstance.maxSize 512

variable {L n : ℕ} {v g t : ℝ}
open Mott.Wind Mott.Wind.Resolvent


def test (v g : ℝ) (φ : ℝ → ℝ) (i : Axis) (L : ℕ) :=
  ∑' n, ∑ h : History L n, mass v g h *
    ∑ C ∈ cycles h.1, φ ((C.card:ℝ)/(L^3:ℕ)) * (WC h.2.2 i C:ℝ)^2

def moment (v g : ℝ) (e : ℕ) (i : Axis) (L : ℕ) :=
  test v g (fun x => x^e) i L

theorem moment_eq (v : ℝ) (hg : 0 < g) (e : ℕ) (i : Axis) (L : ℕ) :
    moment v g e i L = Recorder.exactMean Recorder.squares
      (fun j => ((j:ℝ)/((L^3:ℕ):ℝ))^e) L g⁻¹ (v*g) i := by
  unfold moment test Recorder.exactMean Mott.Wind.block
  simp_rw [mass_eq v hg]
  rfl

def residue (v g t : ℝ) (L : ℕ) :=
  2*area_error v g t L +
    avg v g (fun σ : Perm L => |fraction (L^3 / Nat.log 2 L) σ - t|)

theorem dev_eq (hL : 0 < L) (t : ℝ) (σ : Perm L) (k : ℕ) :
    |Bead.number k σ - ((L^3:ℕ):ℝ)*t| = (L:ℝ)^3 * |fraction k σ - t| := by
  change |Bead.number k σ - ((L^3:ℕ):ℝ)*t| =
    (L:ℝ)^3 * |Bead.number k σ / ((L^3:ℕ):ℝ) - t|
  rw [Nat.cast_pow]
  conv_rhs => lhs; rw [← abs_of_pos (by positivity : 0 < (L:ℝ)^3)]
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ (by positivity)]

theorem expected_eq (hL : 0 < L) (v : ℝ) (hg : 0 < g) (i : Axis) (t β : ℝ) (e : ℕ) :
    Mott.BeadLaw.expected L g⁻¹ (v*g) i t β e / (L:ℝ)^3 =
      residue v g t L + β*(moment v g e i L/L) := by
  rw [Mott.BeadLaw.expected,thermal_avg v hg,moment_eq v hg]
  have he : Mott.Wind.Resolvent.Bead.deviation (L^2) (L^3 / Nat.log 2 L) (p := L^3) t =
      (fun σ : Perm L => (L:ℝ)^3 * (2*|fraction (L^2) σ - t| +
        |fraction (L^3 / Nat.log 2 L) σ - t|)) := by
    ext σ
    rw [Bead.deviation,dev_eq hL,dev_eq hL]
    ring
  rw [he,avg_scale,avg_add,avg_scale,residue,area_error,add_div,mul_div_cancel_left₀ _ (by positivity)]
  congr 1
  field_simp

end Sweep.Grains
