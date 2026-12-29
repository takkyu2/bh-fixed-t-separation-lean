module

public import Winding.Product
public import Mott.Words

/-! # The second moment of the sum over all labels -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Full
set_option synthInstance.maxSize 512

open scoped Matrix.Norms.Operator
open NormedSpace

variable {L K n m : ℕ} {r B t : ℝ}


variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {p : ℕ}

def fullSquare (J : Family S p) :=
  (∑ σ : Wiring p, ∑ x : Config S p, J univ (x,0) (x ∘ σ,2)) / (p.factorial:ℝ)

theorem full_factor (π τ : Wiring p) (d : Vector p) :
    (∑ σ : Wiring p, factor univ π d τ (τ * σ) 0 2) = (∑ j, d j)^2 := by
  rw [sum_eq_single_of_mem (τ⁻¹ * π * τ) (mem_univ _)]
  · simp only [factor,← mul_assoc,mul_inv_cancel,one_mul,ite_true,jet_square,tagged,
      Equiv.sum_comp τ d]
  intro σ _ hn
  have hh : π * τ ≠ τ * σ := by
    intro he
    exact hn (by rw [mul_assoc,he,inv_mul_cancel_left])
  rw [factor,ite_eq_right hh]

omit [DecidableEq S] in
theorem full_frame (R : Record S A) (π : A → Wiring p) (d : A → Vector p)
    (u : Occ S p) (τ : Wiring p) :
    (∑ σ : Wiring p, transfer R π d univ ((u,τ),0) ((u,τ*σ),2)) =
      ∑ z, R.part u u z * (∑ j, d z j)^2 := by
  simp only [transfer,of_apply]
  rw [sum_comm]
  simp only [← mul_sum,full_factor]

theorem full_eq {R : Record S A} {π : A → Wiring p} {d : A → Vector p}
    (J : Family S p) (he : transfer R π d univ = framed (J univ)) :
    fullSquare J = ∑ u : Occ S p, ∑ z, R.part u u z * (∑ j, d z j)^2 := by
  have hu (σ : Wiring p) :
      (∑ x : Config S p, J univ (x,0) (x ∘ σ,2)) =
        ∑ u, ∑ τ, transfer R π d univ ((u,τ),0) ((u,τ*σ),2) := by
    rw [he,sum_places]
    rfl
  rw [fullSquare]
  simp_rw [hu]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  simp_rw [full_frame]
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

omit [DecidableEq S] in
theorem route_sum (hp : p ≤ K) (δ : S → S → ℝ) (z : Film S K n m) (π : Reel p n m) :
    (∑ j, routeD hp δ z π j) = ∑ x, filmD hp δ z x := by
  unfold routeD
  rw [sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  exact Equiv.sum_comp (offsetPerm π u) (fun a => filmD hp δ z (u,a))

theorem mesh_square (hp : p ≤ K) (n m : ℕ) (δ : S → S → ℝ)
    (B : Matrix S S ℝ) (h t : ℝ) :
    fullSquare (meshed p n m δ B h t) =
      ∑ z : Film S K n m, canonW p B h t z * (∑ x, filmD hp δ z x)^2 := by
  rw [full_eq (meshed p n m δ B h t) (show_jet hp δ univ B h t n m)]
  conv_lhs =>
    enter [2,u]
    rw [← windTogether.sum_comp]
  conv_lhs => simp only [Fintype.sum_prod_type,symm_apply_apply,show_part]
  simp_rw [route_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  conv_rhs => rw [← Weighted.const_eval _ (spool_total hp z) ((∑ x, filmD hp δ z x)^2)]
  simp only [Weighted.eval,mul_sum]
  refine sum_congr rfl fun π _ => ?_
  have hx := part_diag (period K n m B h t) p z (fun _ => (spool hp z).w π *
    (∑ x, filmD hp δ z x)^2)
  simp only [mul_assoc]
  exact hx

theorem law_square (hp : p ≤ K) (n m : ℕ) (δ : S → S → ℝ)
    {B : Matrix S S ℝ} (h w : ℝ) (hb : ∀ x y, 0 ≤ B x y)
    (ht : 0 ≤ w / ((n+1:ℕ):ℝ)) :
    (fixedLaw K n m p h hb ht).unit.eval (fun z => (∑ x, filmD hp δ z x)^2) =
      fullSquare (meshed p n m δ B h (w / ((n+1:ℕ):ℝ))) /
        symTrace (mesh p (m+1) (n+1) h w B) := by
  rw [Weighted.unit_eval,fixed_eval,fixed_total hp,mesh_square hp]

omit [DecidableEq S] in
theorem continuous_square : Continuous (fullSquare (S := S) (p := p)) := by
  unfold fullSquare
  refine (continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun x _ => ?_).div_const _
  exact (continuous_apply univ).matrix_elem _ _

end Mott.Wind.Full
