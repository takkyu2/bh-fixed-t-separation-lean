module

public import Sweep.TicketLoss

/-! # Stationarity of general observables of the canonical permutation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}


abbrev Observable (L p : ℕ) := Config (Site L) p → Wiring p → ℝ

def invariant (f : Observable L p) :=
  ∀ x (τ σ : Wiring p), f (x ∘ τ) σ = f x (τ * σ * τ⁻¹)

def traceOf (K : LabelKernel (Site L) p) (f : Observable L p) :=
  (∑ x, ∑ σ : Wiring p, K x (x ∘ σ) * f x σ) / p.factorial

variable {f g : Observable L p}

omit [NeZero L] in
theorem invariant.change (hf : invariant f) {K : LabelKernel (Site L) p} (hk : Anonymous K)
    (x : Config (Site L) p) (τ : Wiring p) :
    ∑ σ : Wiring p, K (x ∘ τ) ((x ∘ τ) ∘ σ) * f (x ∘ τ) σ =
      ∑ σ : Wiring p, K x (x ∘ σ) * f x σ := by
  rw [← Equiv.sum_comp (MulAut.conj τ).toEquiv
    (fun σ : Wiring p => K x (x ∘ σ) * f x σ)]
  refine sum_congr rfl fun σ _ => ?_
  change _ = K x (x ∘ (τ * σ * τ⁻¹ : Wiring p)) * f x (τ * σ * τ⁻¹)
  have he : (x ∘ (τ * σ * τ⁻¹ : Wiring p)) ∘ τ = (x ∘ τ) ∘ σ := by ext i; simp
  rw [← hk x _ τ,he,hf x τ σ]

omit [NeZero L] in
theorem invariant.trace (hf : invariant f) {K : LabelKernel (Site L) p} (hk : Anonymous K) :
    traceOf K f = ∑ u, ∑ σ, wire K u u σ * f (place u) σ := by
  rw [traceOf,sum_places,sum_div]
  refine sum_congr rfl fun u _ => ?_
  simp_rw [hf.change hk]
  have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ hp,sum_div]
  simp only [wire,div_mul_eq_mul_div]

theorem trace_shift (J : ℕ) (b t r : ℝ) (a : Site L)
    (he : ∀ x σ, g (fun i => x i + a) σ = f x σ) :
    traceOf (slice p b (cubicRates L r) t ^ J) g =
      traceOf (slice p b (cubicRates L r) t ^ J) f := by
  unfold traceOf
  rw [← Equiv.sum_comp (slide a)]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun σ _ => congrArg₂ (· * ·) ?_ ?_
  · exact shift_pow _ _ _ _ x (x ∘ σ) a
  exact he x σ

variable {J : ℕ} {b t r : ℝ}
variable (P : MeshLaw (L^3) J (cubicRates L r) b t)

theorem stationarity {f g : Observable L (L^3)} (hf : invariant f) (hg : invariant g)
    (a : Site L) (he : ∀ x σ, g (fun i => x i + a) σ = f x σ) :
    P.law.eval (fun q => g (place q.1) q.2) =
      P.law.eval (fun q => f (place q.1) q.2) := by
  have hh := trace_shift J b t r a he
  rw [hg.trace ((slice_anonymous _ _ _ _).pow _), hf.trace ((slice_anonymous _ _ _ _).pow _)] at hh
  rw [MeshLaw.law,Weighted.unit_eval,Weighted.unit_eval]
  exact congrArg (fun v => v / (tips (P.pos J)).total)
    (by simpa only [Weighted.eval,tips,Fintype.sum_prod_type] using hh)

end Mott.Profile
