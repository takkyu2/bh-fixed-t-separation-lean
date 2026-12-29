module

public import Sweep.BeadFilm
public import Sweep.TicketThermal

/-! # Removing the finite time mesh for the signed deviation and section moment -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.BeadLaw
set_option synthInstance.maxSize 512

variable {L K n m p k : ℕ} {r w : ℝ}
open Mott.Wind Mott.Wind.Resolvent Bead Marked


theorem number_central (p k : ℕ) : Central (Bead.number (p := p) k) := by
  intro τ σ
  unfold Bead.number
  rw [← Equiv.sum_comp τ]
  simp only [Marked.orbit_conj]

theorem deviation_central (p j k : ℕ) (t : ℝ) :
    Central (Bead.deviation (p := p) j k t) := by
  intro τ σ
  unfold Bead.deviation
  rw [number_central p j τ σ,number_central p k τ σ]

theorem turn_trace (hp : L^3 ≤ K) (n m : ℕ) (hr : 0 ≤ r) (hw : 0 ≤ w)
    {f : Wiring (L^3) → ℝ} (hf : Central f) :
    (actual hp n m 0 (cubic_positive (L := L) hr) (div_nonneg hw (by positivity :
      0 ≤ ((n+1:ℕ):ℝ)))).eval (fun z => f (Mott.turn z.2)) =
      observable (cubicMesh L (m+1) (n+1) r 0 w) f := by
  rw [actual_eval,fixed_eval,fixed_total hp,observable]
  have he := reel_trace hp n m (cubicRates L r) 0 w (fun _ => f)
  rw [← he,cubicMesh,wire_trace (mesh_anonymous _ _ _ _ _ _) hf]
  rfl

def value (L K : ℕ) (hp : L^3 ≤ K) (n m : ℕ) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (i : Axis) (t β : ℝ) (e : ℕ) :=
  (actual hp n m 0 (cubic_positive (L := L) hr) (div_nonneg hw (by positivity :
    0 ≤ ((n+1:ℕ):ℝ)))).eval (fun z => Book.beadRead L e t β (filmD hp (seam i) z.1) z.2)

def expected (L : ℕ) (r B : ℝ) (i : Axis) (t β : ℝ) (e : ℕ) :=
  thermalMean L r B (Bead.deviation (L^2) (L^3/Nat.log 2 L) t) +
    β*((L:ℝ)^2 * Recorder.exactMean Recorder.squares (fun j => ((j:ℝ)/((L^3:ℕ):ℝ))^e) L r B i)

theorem value_limit (hL : 3 ≤ L) (hp : L^3 ≤ K) (m : ℕ) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (i : Axis) (t β : ℝ) (e : ℕ) :
    Tendsto (fun n => value L K hp n m hr hw i t β e) atTop
      (𝓝 (expected L r (((m+1:ℕ):ℝ)*w) i t β e)) := by
  have hf := (to_thermal (by omega : 0 < L) (m+1) r w hr hw
    (Bead.deviation (L^2) (L^3/Nat.log 2 L) t)).comp (tendsto_add_atTop_nat 1)
  have hg := Recorder.mesh_limit Recorder.squares (fun j => ((j:ℝ)/((L^3:ℕ):ℝ))^e)
    hL hp m 0 hr hw i
  simp only [value,Book.beadRead,Weighted.eval_add,Weighted.eval_mul,turn_trace hp _ _ hr hw
    (deviation_central _ _ _ _)]
  exact hf.add ((hg.const_mul ((L:ℝ)^2)).const_mul β)

end Mott.BeadLaw
