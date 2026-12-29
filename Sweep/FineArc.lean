module

public import Sweep.OpenArcPanel
public import Sweep.SharpCore

/-! # Fixed families of pins with an arbitrarily small loss -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Atlas

variable {H L p N M C S j l k m i : ℕ} [NeZero L] [NeZero p]
  {ε D c r Z ξ η α ρ δ : ℝ} {ℓ : Layout H} {Y : Weighted (Tip (Site L) p)}

theorem fine_arc_panel (B : StripPanel ℓ N M C S ε D Y) (hw : ThinRim ℓ ε) (h : ℓ.Density l j)
    (hc : 0 ≤ c) (hp : (p:ℝ) ≤ c*ℓ.space) (E : Finset (Fin p)) (t : ℕ) :
    Y.eval (arcHits E (ℓ.area L l)) ≤
      2 * (1/(ℓ.capacity:ℝ) + ε^4 +
        c * (((t:ℝ)+1)*(2*absorberFactor H M)/p + Y.eval (fun q => blindFraction E t q.2)) +
        (omitFraction ℓ D ε + ε)) := by
  let a := 1/(ℓ.capacity:ℝ) + ε^4 + c * (((t:ℝ)+1)*(2*absorberFactor H M)/p)
  let g := fun A => 2 * (a + (ℓ.vacancy A 0 + ℓ.capacity / ((ℓ.b^ℓ.d:ℕ):ℝ)^3 + ε))
  let f := fun q : Tip (Site L) p =>
    arcHits E (ℓ.area L l) q - (2*c) * blindFraction E t q.2
  have hall : ∀ A, StripApplies ℓ N M C S ε f g A := by
    intro A ι _ _ F u σ hr
    have ht := hr.arc_cond h hc hp E t
    dsimp only [f,g,a]
    rw [Weighted.eval_sub,Weighted.eval_mul]
    linarith only [ht,B.zone.thin_loss hw h.fits A]
  have he := B.apply _ _ hall
  unfold f g a at he
  simp only [Weighted.eval_sub,Weighted.eval_mul,Weighted.eval_add,
    Weighted.const_eval _ B.mass] at he
  unfold omitFraction
  linarith only [he,B.fraction 0 (Nat.zero_le _)]

theorem fine_arc_family (B : StripPanel ℓ N M C S ε D Y) (hw : ThinRim ℓ ε) (htotal : Y.total = 1)
    (h : ℓ.Density l j)
    (hc : 0 ≤ c) (hp : (p:ℝ) ≤ c*ℓ.space)
    (hδ : δ ≤ 1) (hη : δ*p ≥ 2) (k : ℕ) :
    ∃ E : Finset (Fin p), E.card ≤ k ∧
      Y.eval (arcHits E (ℓ.area L l)) ≤
        2 * (1/(ℓ.capacity:ℝ) + ε^4 +
          c * (2*δ*(2*absorberFactor H M) + (1-δ)^k) + (omitFraction ℓ D ε + ε)) := by
  let t := ⌈δ*p⌉₊
  obtain ⟨E,he,hb⟩ := choose_pins Y htotal Prod.snd hδ (Nat.le_ceil (δ*p)) k
  refine ⟨E,he,(fine_arc_panel B hw h hc hp E t).trans ?_⟩
  have hu : (t:ℝ)+1 ≤ 2*δ*p := by
    linarith only [Nat.ceil_lt_add_one (by linarith : 0 ≤ δ*p),hη]
  have hv : ((t:ℝ)+1)*(2*absorberFactor H M)/p ≤ 2*δ*(2*absorberFactor H M) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos p)),mul_right_comm (2*δ)]
    exact mul_le_mul_of_nonneg_right hu (mul_pos zero_lt_two (absorberFactor_pos ℓ.width _)).le
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add hv hb) hc)) le_rfl) zero_le_two

end Mott.Wind

