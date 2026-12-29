module

public import Sweep.TicketSite
public import Sweep.Crowd

/-! # Translation averages of products with a full-volume cycle statistic -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marked
set_option synthInstance.maxSize 512


variable {L J p : ℕ} [NeZero L] {h t r : ℝ}

variable (P : MeshLaw (L^3) J (cubicRates L r) h t)
variable {A : Weighted (Site L)}
open Tip

theorem box_mean {F : Wiring (L^3) → Fin (L^3) → ℝ}
    (hf : covariant F) (ha : A.total = 1) :
    P.law.eval (fun q => A.eval (fun s => ∑ i ∈ seatsAt q.1 s, F q.2 i)) =
      P.law.eval (fun q => (∑ i, F q.2 i) / (L^3:ℕ)) := by
  simp only [seatsAt,sum_filter]
  change P.law.eval (fun q => A.eval (fun x => atSite F x (place q.1) q.2)) = _
  rw [P.law.eval_swap A]
  simp_rw [site_mean P hf]
  exact A.const_eval ha _

omit [NeZero L] in
theorem gram_conj (τ σ : Wiring p) : gramMass (τ*σ*τ⁻¹) = gramMass σ := by
  rw [gramMass,gramMass,tag,tag,← Equiv.sum_comp τ]
  simp only [orbit_conj]

theorem mass_weight {w : Wiring (L^3) → ℝ}
    (hw : ∀ τ σ, w (τ*σ*τ⁻¹) = w σ) (ha : A.total = 1) (k : ℕ) :
    P.law.eval (fun q => q.localMass k A * w q.2) =
      P.law.eval (fun q => mass k q.2 * w q.2) := by
  have hc : covariant (fun σ i => flag (Long k σ i) * w σ) := by
    intro τ σ i
    simp only [Long,hw,orbit_conj]
  have h := box_mean P hc ha
  simp only [← sum_mul,Weighted.eval_right,← div_mul_eq_mul_div] at h
  unfold localMass census count mass
  simpa only [seatsAt,sum_filter] using h

theorem mass_mean (ha : A.total = 1) (k : ℕ) :
    P.law.eval (fun q => q.localMass k A) = P.law.eval (fun q => mass k q.2) := by
  simpa only [mul_one] using mass_weight P (w := fun _ => 1) (fun _ _ => rfl) ha k

theorem spread_mean (ha : A.total = 1) (k m : ℕ) :
    P.law.eval (fun q => q.spread k m A) =
      P.law.eval (fun q => mass m q.2) - P.law.eval (fun q => mass k q.2) := by
  unfold Tip.spread Tip.rim
  simp only [Weighted.eval_sub]
  rw [← mass_mean P ha,← mass_mean P ha k]
  rfl

theorem link_mean (ha : A.total = 1) :
    P.law.eval (fun q => A.eval (fun s => ∑ i ∈ seatsAt q.1 s, lengthFrac q.2 i)) =
      P.law.eval (fun q => gramMass q.2) := by
  have hc : covariant (lengthFrac (p := L^3)) := by
    intro τ σ i
    simp only [lengthFrac,orbit_conj]
  simp only [mass_repr]
  exact box_mean P hc ha

end Mott.Marked
