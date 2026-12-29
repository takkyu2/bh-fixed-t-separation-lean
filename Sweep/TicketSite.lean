module

public import Sweep.TicketYoung
public import Sweep.Homogeneous

/-! # Exact translation averaging for any conjugation-equivariant label statistic -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marked
set_option synthInstance.maxSize 512


variable {L J p : ℕ} [NeZero L] {h t r : ℝ}

def covariant (f : Wiring p → Fin p → ℝ) :=
  ∀ (τ σ : Wiring p) (i : Fin p), f (τ*σ*τ⁻¹) (τ i) = f σ i

def atSite (f : Wiring p → Fin p → ℝ) (a : Site L) (x : Config (Site L) p)
    (σ : Wiring p) := ∑ i, if x i = a then f σ i else 0

def siteTrace (K : LabelKernel (Site L) p) (f : Wiring p → Fin p → ℝ) (a : Site L) :=
  (∑ x, ∑ σ : Wiring p, K x (x ∘ σ) * atSite f a x σ) / p.factorial

variable {f : Wiring p → Fin p → ℝ}

omit [NeZero L] in
theorem site_change (hf : covariant f) {K : LabelKernel (Site L) p} (hk : Anonymous K)
    (a : Site L) (x : Config (Site L) p) (τ : Wiring p) :
    ∑ σ : Wiring p, K (x ∘ τ) ((x ∘ τ) ∘ σ) * atSite f a (x ∘ τ) σ =
      ∑ σ : Wiring p, K x (x ∘ σ) * atSite f a x σ := by
  rw [← Equiv.sum_comp (MulAut.conj τ).toEquiv
    (fun σ : Wiring p => K x (x ∘ σ) * atSite f a x σ)]
  refine sum_congr rfl fun σ _ => ?_
  change _ = K x (x ∘ (τ * σ * τ⁻¹ : Wiring p)) * atSite f a x (τ * σ * τ⁻¹)
  have he : (x ∘ (τ * σ * τ⁻¹ : Wiring p)) ∘ τ = (x ∘ τ) ∘ σ := by ext i; simp
  rw [← hk x _ τ,he]
  congr 1
  unfold atSite
  rw [← Equiv.sum_comp τ (fun i => if x i = a then f (τ * σ * τ⁻¹) i else 0)]
  simp only [Function.comp_apply,hf τ σ]

omit [NeZero L] in
theorem site_slot (hf : covariant f) {K : LabelKernel (Site L) p} (hk : Anonymous K)
    (a : Site L) :
    siteTrace K f a = ∑ u, ∑ σ, wire K u u σ * atSite f a (place u) σ := by
  rw [siteTrace,sum_places,sum_div]
  refine sum_congr rfl fun u _ => ?_
  simp_rw [site_change hf hk]
  have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hp, sum_div]
  simp only [wire,div_mul_eq_mul_div]

theorem site_shift (J : ℕ) (h t r : ℝ) (f : Wiring p → Fin p → ℝ) (a b : Site L) :
    siteTrace (slice p h (cubicRates L r) t ^ J) f (b+a) =
      siteTrace (slice p h (cubicRates L r) t ^ J) f b := by
  unfold siteTrace
  rw [← Equiv.sum_comp (slide a)]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun σ _ => congrArg₂ (· * ·) ?_ ?_
  · exact shift_pow _ _ _ _ x (x ∘ σ) a
  change atSite f (b+a) (fun i => x i + a) σ = _
  simp only [atSite,add_left_inj]

variable (P : MeshLaw (L^3) J (cubicRates L r) h t)
variable {F : Wiring (L^3) → Fin (L^3) → ℝ}

theorem site_mean (hf : covariant F) (a : Site L) :
    P.law.eval (fun q => atSite F a (place q.1) q.2) =
      P.law.eval (fun q => (∑ i, F q.2 i) / (L^3:ℕ)) := by
  have hh (x : Site L) :
      P.law.eval (fun q => atSite F x (place q.1) q.2) =
        siteTrace (slice (L^3) h (cubicRates L r) t ^ J) F x / (tips (P.pos J)).total := by
    rw [site_slot hf ((slice_anonymous _ _ _ _).pow _),MeshLaw.law,Weighted.unit_eval]
    simp only [Weighted.eval,tips,Fintype.sum_prod_type]
  have he (q : Tip (Site L) (L^3)) :
      (∑ i, F q.2 i) = ∑ x, atSite F x (place q.1) q.2 := by
    unfold atSite
    rw [sum_comm]; simp
  simp_rw [he]
  rw [Weighted.eval_div,P.law.eval_sum univ (fun x q => atSite F x (place q.1) q.2),
    ← Equiv.sum_comp (Equiv.addLeft a)]
  simp only [Equiv.coe_addLeft,hh,site_shift,sum_const,card_univ,site_card,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne L)) : ((L^3:ℕ):ℝ) ≠ 0)]

end Mott.Marked
