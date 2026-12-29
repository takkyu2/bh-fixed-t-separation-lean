module

public import Sweep.LegGrid
public import Sweep.ContactBudget

/-! # Prefix contact estimates including bounded leg observables -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}

variable {J : ℕ} {b t r : ℝ}
variable (P : MeshLaw (L^3) J (cubicRates L r) b t)
variable {H l d : ℕ} {ℓ : Layout H} {z w : ℝ}
open Tip
variable {κ h M N C₀ S : ℕ} {ε δ ξ D y : ℝ}



variable {A₀ : Site L → Site L → ℝ}
variable {U : Finset (Fin (L^3))} {v₁ v₂ : Fin (L^3)} {F Φ : Wiring (L^3) → ℝ}

omit [NeZero L] in
theorem draw_direct (ι : Type) [Fintype ι] [Nonempty ι] (F : Tip (Site L) (L^3) → ℝ) :
    (P.draw ι).eval (fun z => F z.1) = P.law.eval F := by
  rw [MeshLaw.draw,Weighted.paired_eval]
  simp only [Weighted.const_eval _ (unif_total _)]

theorem sensor_close (hA : ∀ z w, |A₀ z w| ≤ 1) (hc : 0 < C) (hT : Marks.Test U v₁ v₂ F Φ) (n : ℕ) (b' u' : ℝ)
    (hu : (P.draw (ℓ.Index h)).eval (fun z => uneven z.1 (ℓ.area L h z.2)) ≤ u')
    (hg : |(P.draw (ℓ.Index h)).eval (fun z =>
      sensor A₀ v₁ v₂ z.1 * (z.1.rankMass U v₁ n C (ℓ.area L h z.2) * z.1.rankMass U v₂ n C (ℓ.area L h z.2) * Φ z.1.2))| ≤ b') :
    |P.law.eval (fun q => sensor A₀ v₁ v₂ q * geometric U v₁ v₂ n Φ q.2)| ≤ b' + err C u' 33 := by
  have hp := mean_err (P.draw (ℓ.Index h)) (P.draw_total (ℓ.Index h)) C
    (U := fun z => uneven z.1 (ℓ.area L h z.2)) (fun _ => Spray.peak_pos _ _) hu
    (grid_energy P ℓ h)
  rw [← draw_direct P (ℓ.Index h) (fun q => sensor A₀ v₁ v₂ q * geometric U v₁ v₂ n Φ q.2)]
  exact Weighted.transfer_abs _ hg hp fun z _ =>
    contract_sensor hA v₁ v₂ z.1 (contact_compare z.1 (ℓ.area L h z.2) hc hT n)

set_option maxHeartbeats 400000 in
theorem sensor_mesh (hA : ∀ z w, |A₀ z w| ≤ 1) (G : Route ℓ h (κ+1) M C k ε) (B : StackPanel ℓ κ N M C₀ S ε D P.law)
    (hf : Affordable G a D δ z) {v : ℕ} (hv : 0 < v) (hs : ℓ.sideAt h*v ≤ L)
    (hδ : 1/(v:ℝ) ≤ δ) (hv' : v ≤ ℓ.sideAt h)
    (hh : h < ℓ.d) (hw : L ≤ 6*ℓ.b * ℓ.sideAt ℓ.d) (hL : 3 ≤ L)
    (ht : Room (Fintype.card (ℓ.Index h)) (L^3) J (6*ℓ.sideAt h) (ℓ.sideAt h ^ 3)
      k (2*a) t r 1 δ) (hm : a ≤ k) (hk : k ≤ L^3)
    (hc : 0 < C) (hr : regular P.law ℓ h a θ z)
    (hT : Marks.Test U v₁ v₂ F Φ) (n : ℕ) :
    |P.law.eval (fun q => sensor A₀ v₁ v₂ q * geometric U v₁ v₂ n Φ q.2)| ≤ contactCost ℓ.b C δ z
        (P.law.eval (fun q => Marked.mass a q.2) - P.law.eval (fun q => Marked.mass k q.2)) := by
  let w' := P.law.eval (fun q => Marked.mass a q.2) - P.law.eval (fun q => Marked.mass k q.2)
  have ht₁ := calm P C (R := G.small.rad ℓ) hf.small hr (le_refl w')
  have ht₂ := calm P C (R := G.large.rad ℓ) hf.large hr (le_refl w')
  have hd := (G.bound B hc hm ht₁ ht₂).trans (mul_le_mul_of_nonneg_left
    (add_le_add hf.penalty le_rfl) zero_le_two)
  have hn : 0 ≤ travelCost ℓ.b := by unfold travelCost; positivity
  have hl := uneven_average P hv hs hh hw
  have hb : 210/(v:ℝ) ≤ 210*δ := by
    rw [show 210/(v:ℝ) = 210*(1/(v:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left hδ (by norm_num)
  have hu := hl.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd hn) (by norm_num)) hb)
  have hs' : 1/(ℓ.sideAt h:ℝ)^3 ≤ δ :=
    (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < (v:ℝ))
      (by exact_mod_cast hv'.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _))).trans hδ
  have hg := (sensor_grid P hA hT hh.le B.zone hL ht hk n C).trans
    (mul_le_mul_of_nonneg_left (show 3*δ + 1/(ℓ.sideAt h:ℝ)^3 ≤ 4*δ from by
      linarith only [hs']) (sq_nonneg _))
  exact sensor_close P (ℓ := ℓ) (h := h) hA hc hT n _ _ hu hg

end Mott.Profile
