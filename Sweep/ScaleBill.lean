module

public import Sweep.ScaleFit

/-! # Normalizing by volume leaves only a polynomial in the auxiliary scale -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Scale
set_option synthInstance.maxSize 512


open Atlas Atlas.Stack Mott.Patch Wind.Resolvent Sweep.Chain
open Schedule (Moderate)
variable {e z u g H L m N M κ : ℕ} {ℓ : Layout H}
set_option exponentiation.threshold 4096

namespace Parameters
variable (p : Parameters)

def factor (v : ℝ) (e z : ℕ) :=
  budgetBill (p.comparison e z) (depth z) (depth z) (p.sizeCut z)
    (timeCut (p.comparison e z) (depth z)) 1 (freqCut (p.comparison e z)) (p.probes z) v 1

private def normalized (v q a r t c d : ℝ) :=
  (q*t+1)*((6*(3*v) + (4*(4+10*a^2)*q + c*(q+12288000*q^2*a^2))) +
    2*c*(4/3*((4*(4*(3*q + 48018*(3*v))*(1+512000*q)) +
      (67584000*q^2*a^2+3*q+4*d+3*r^2*q^2)) + 48018)) + 4)

private theorem normalized_poly (v : ℝ) {q a r t c d : ℕ → ℝ}
    (hq : Moderate q) (ha : Moderate a) (hr : Moderate r) (ht : Moderate t)
    (hc : Moderate c) (hd : Moderate d) :
    Moderate (fun z => normalized v (q z) (a z) (r z) (t z) (c z) (d z)) := by
  unfold normalized
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul


theorem factor_poly (v : ℝ) (e : ℕ) : Moderate (fun z => p.factor v e z) := by
  have hq := p.comparison_poly e
  have hp := p.probes_poly
  have hs := p.size_poly
  have hf := freq_poly hq
  have hc := price_poly hq
  have hb := background_poly hq
  simpa only [normalized,factor,budgetBill,invoice,baseBudget,basicFee,spending,Nat.cast_one,
    one_pow,mul_one] using normalized_poly v hq hs hf hp hc hb

set_option maxHeartbeats 400000 in
theorem bill_scale {Q D A t : ℕ} {v R E : ℝ} (hL : 0 < L) (hE : E ≤ (L:ℝ)^3) :
    budgetBill Q D D A t L R (p.densityRate z L) v E ≤
      (L:ℝ)^3 * budgetBill Q D D A t 1 R (p.probes z) v 1 := by
  refine (invoice_mono Q D D A t L R (p.density_pos z hL).le le_rfl le_rfl hE).trans_eq ?_
  unfold budgetBill invoice baseBudget basicFee spending
  rw [mul_assoc (Q:ℝ) ((L:ℝ)^3),mul_comm ((L:ℝ)^3) (p.densityRate z L),p.density_mul z hL]
  simp only [Nat.cast_one,one_pow,mul_one]
  ring

end Parameters

end Mott.Wind.Scale
