module

public import Sweep.LegBias

/-! # Changing canonical slots to all named configurations without losing endpoint scores -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {p n k l r : ℕ} {f g : Wiring p} {P : Finset (Fin p)}
  {x y a b z : Fin p} {i j h : Fin r} {X : Fin r → Fin p} {τ : Wiring r}


variable {S : Type} [Fintype S] {A : S → S → ℝ} {Y : Weighted (Tip S p)} {B : ℝ}
open Tip Profile

omit [Fintype S] in
theorem signed_conj (A : S → S → ℝ) (k : ℕ) (u : Fin p → S) (f e : Wiring p) :
    signedBias A k u (e*f*e⁻¹) = signedBias A k (u ∘ e) f := by
  let a := Equiv.arrowCongr (Equiv.refl (Fin 2)) e
  rw [signedBias,signedBias,← unif_equiv a]
  refine Weighted.eval_congr _ fun X _ => ?_
  have hh : a X = e ∘ X := rfl
  simp [hh,bias,pairLong,Long,Marked.orbit_conj,Perm.sameCycle_conj]

omit [Fintype S] in
theorem signed_change {K : LabelKernel S p} (hk : Anonymous K) (A : S → S → ℝ)
    (k : ℕ) (x : Config S p) (τ : Wiring p) :
    ∑ σ : Wiring p, K (x ∘ τ) ((x ∘ τ) ∘ σ) * signedBias A k (x ∘ τ) σ =
      ∑ σ : Wiring p, K x (x ∘ σ) * signedBias A k x σ := by
  rw [← Equiv.sum_comp (MulAut.conj τ).toEquiv
    (fun σ : Wiring p => K x (x ∘ σ) * signedBias A k x σ)]
  refine sum_congr rfl fun σ _ => ?_
  change _ = K x (x ∘ (τ * σ * τ⁻¹ : Wiring p)) * signedBias A k x (τ * σ * τ⁻¹)
  have he : (x ∘ (τ * σ * τ⁻¹ : Wiring p)) ∘ τ = (x ∘ τ) ∘ σ := by
    ext i; simp
  rw [signed_conj,← hk x _ τ,he]

def signedTrace (K : LabelKernel S p) (A : S → S → ℝ) (k : ℕ) :=
  (∑ σ : Wiring p, ∑ x : Config S p, K x (x ∘ σ) * signedBias A k x σ) / p.factorial

theorem signed_wire [DecidableEq S] {K : LabelKernel S p} (hk : Anonymous K)
    (A : S → S → ℝ) (k : ℕ) :
    signedTrace K A k = ∑ u, ∑ σ, wire K u u σ * signedBias A k (place u) σ := by
  rw [signedTrace,sum_comm,sum_places,sum_div]
  refine sum_congr rfl fun u _ => ?_
  simp_rw [signed_change hk]
  have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ hp,sum_div]
  simp only [wire,div_mul_eq_mul_div]

end Mott.Marks
