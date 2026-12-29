module

public import Sweep.Model
public import Winding.Physical
public import Mott.ChargeDecay

/-! # Conversion between hopping and repulsion units at fixed positive g -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

theorem scaled_H (L : ℕ) (v : ℝ) (hg : 0 < g) :
    -v • H L g = -(v*g) • Mott.labelledH L g⁻¹ := by
  change -v • (g • diagonal (fun x : Mott.Named L => Mott.potential (Mott.occupation x)) -
    ∑ e : Mott.Edge L, Mott.move (L^3) (Mott.src e) (Mott.dst e)) = _
  rw [Mott.labelledH, smul_sub, smul_smul, smul_sub, smul_smul, neg_mul, neg_mul,
    mul_inv_cancel_right₀ hg.ne']

theorem seam_eq (v : ℝ) (hg : 0 < g) (σ : Perm L) :
    seam v g σ = Mott.insertedTrace (Mott.labelledThermal L g⁻¹ (v*g)) σ := by
  rw [seam, scaled_H _ v hg]
  rfl

theorem Z_eq (L : ℕ) (v : ℝ) (hg : 0 < g) :
    Z L v g = Mott.Z L g⁻¹ (v*g) := by
  rw [Z, ← Mott.partition_trace]
  simp_rw [seam_eq v hg]

theorem law_eq (v : ℝ) (hg : 0 < g) (σ : Perm L) :
    law v g σ = Mott.prob L g⁻¹ (v*g) σ := by
  rw [law, seam_eq v hg, Z_eq _ v hg]
  rfl

theorem pair_eq (v : ℝ) (hg : 0 < g) (L : ℕ) :
    P₂ v g L = Mott.P₂ L g⁻¹ (v*g) := by
  unfold P₂
  simp_rw [law_eq v hg]
  rfl

theorem rate_eq (v : ℝ) (hg : 0 < g) (x : Config L) (e : Event L) :
    rate v g x e = Mott.rate g⁻¹ (v*g) x e := by
  unfold Mott.rate
  rw [mul_inv_cancel_right₀ hg.ne']
  rfl

theorem mass_eq (v : ℝ) (hg : 0 < g) (h : History L n) :
    mass v g h = Mott.mass g⁻¹ (v*g) h := by
  rw [mass, Z_eq _ v hg, weight]
  simp_rw [rate_eq v hg]
  rfl

theorem total_eq (v : ℝ) (hg : 0 < g) (i : Axis) (L : ℕ) :
    total v g i L = Mott.W₂ L g⁻¹ (v*g) i := by
  unfold total
  simp_rw [mass_eq v hg]
  rfl

theorem I_eq (v : ℝ) (hg : 0 < g) (i : Axis) (L : ℕ) :
    I v g i L = Mott.Wind.I L g⁻¹ (v*g) i := by
  unfold I
  simp_rw [mass_eq v hg]
  rfl

theorem J_eq (v : ℝ) (hg : 0 < g) (i : Axis) (L : ℕ) :
    J v g i L = Mott.Wind.J L g⁻¹ (v*g) i := by
  unfold J
  simp_rw [mass_eq v hg]
  rfl

theorem Y_eq (v : ℝ) (hg : 0 < g) (i : Axis) (L : ℕ) :
    Y v g i L = g * Mott.stiffness L g⁻¹ (v*g) i := by
  rw [Y, total_eq v hg, Mott.stiffness]
  by_cases hv : v = 0
  · simp [hv]
  by_cases hL : L = 0
  · simp [hL]
  field_simp

theorem Y_curvature (hL : 3 ≤ L) (hv : 0 < v) (hg : 0 < g) (i : Axis) :
    Y v g i L = Mott.Wind.helicity L g g⁻¹ v i := by
  rw [Y_eq _ hg, Mott.Wind.helicity_scale (by omega) hg (inv_pos.mpr hg).le hv]

/-- B = v g, s = 2 v / g; no volume-dependent parameter is used. -/
theorem exchange_time (v : ℝ) (hg : 0 < g) :
    Mott.beta (2*v/g) g⁻¹ = v*g := by
  unfold Mott.beta
  field_simp

end Sweep
