module

public import Sweep.TicketPoint

/-! # First removing the volume, then sending the auxiliary length to infinity -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

def costMean (C : ℕ) (c b δ Z y x w e : ℝ) :=
  b^2 * (Mott.Marked.outlay C δ Z δ (x-w) + x) + 2*(e + (x-w) + Z⁻¹) +
    4*b*((y + 1/(C:ℝ)) * (33*c))

theorem eq_area_cost (C : ℕ) (c b δ Z : ℝ) (L : ℕ) :
    Mott.Marked.budget (L^3) C (L^2) c b δ Z δ =
      fun x w e => b^2 * (Mott.Marked.outlay C δ Z δ (x-w) + x) + 2*(e + Z⁻¹) +
        4*b*((1/(L:ℝ) + 1/(C:ℝ)) * (33*c)) := by
  have he : ((L^2:ℕ):ℝ)/((L^3:ℕ):ℝ) = 1/(L:ℝ) := by
    by_cases h : L = 0
    · simp [h]
    push_cast
    have hp : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
    field_simp
  unfold Mott.Marked.budget Mott.Marked.fee
  rw [he]

theorem cost_tendsto (C : ℕ) (c b δ Z : ℝ) {y x w e : ℕ → ℝ} {a d f g : ℝ}
    (hy : Tendsto y atTop (𝓝 a)) (hx : Tendsto x atTop (𝓝 d))
    (hw : Tendsto w atTop (𝓝 f)) (he : Tendsto e atTop (𝓝 g)) :
    Tendsto (fun n => costMean C c b δ Z (y n) (x n) (w n) (e n))
      atTop (𝓝 (costMean C c b δ Z a d f g)) := by
  unfold costMean Mott.Marked.outlay
  exact ((Tendsto.const_mul _ ((Tendsto.const_mul _ (tendsto_const_nhds.add
    (Tendsto.const_mul _ ((((hx.sub hw).add (hx.sub hw)).add_const _).add_const _)))).add hx)).add
    (Tendsto.const_mul _ ((he.add (hx.sub hw)).add_const _))).add
      (Tendsto.const_mul _ ((hy.add_const _).mul_const _))

theorem cost_after_volume (hv : 0 ≤ v) (hg : 0 < g) {C : ℕ} {b c δ Z : ℝ}
    (hb : 0 < b) (ht : Tendsto (fun L => tail v g (L^2) L) atTop (𝓝 b))
    (ha : Tendsto (area_error v g b) atTop (𝓝 0)) {k : ℕ} {x : ℝ}
    (hx : Tendsto (tail v g k) atTop (𝓝 x))
    (h : ∀ᶠ L : ℕ in atTop, Mott.Marked.thermal_bound L C k g⁻¹
      (Mott.beta (2*v/g) g⁻¹) c b δ Z) :
    2*b*limsup (P₂ v g) atTop ≤ costMean C c b δ Z 0 x b 0 := by
  have hy : Tendsto (fun L : ℕ => 1/(L:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using! (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hu := (cost_tendsto C c b δ Z hy hx ht ha).div_const (2*b)
  rw [mul_comm,← le_div_iff₀ (by positivity),← hu.limsup_eq]
  refine limsup_le_limsup ?_ (pair_lower hv hg.le).isCoboundedUnder_le hu.isBoundedUnder_le
  filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop k,h] with L hL hK he
  have hl := hK.trans ((Nat.le_mul_self L).trans_eq (sq L).symm)
  have hr := actual_budget hv hg hL hl hb.le he
  rw [eq_area_cost,mul_comm] at hr
  exact (le_div_iff₀ (by positivity)).mpr hr

end Sweep
