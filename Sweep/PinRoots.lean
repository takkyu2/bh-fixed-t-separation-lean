module

public import Sweep.PairCount

/-! # Spatially weighted sums over a prescribed cycle and two distinct cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Loops
set_option synthInstance.maxSize 512

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p q k n : ℕ}


def oneRoot (k : ℕ) (f : Equiv.Perm X → X → ℝ) (σ : Equiv.Perm X) : ℝ :=
  ∑ a, if span σ a = k then f σ a else 0

def twoRoots (k : ℕ) (f : Equiv.Perm X → X → X → ℝ) :=
  oneRoot k fun σ a => oneRoot k (fun τ b =>
    if τ.SameCycle a b then 0 else f τ a b) σ

theorem one_sum (f : Equiv.Perm X → X → ℝ) (hn : Fintype.card X = k+1+p) {v : ℝ}
    (hv : ∀ e : Index (k+1) p ≃ X, (∑ τ, f (seamPerm e τ) (e (.inl 0))) / p.factorial = v) :
    (∑ σ, oneRoot (k+1) f σ) / (Fintype.card X).factorial = v := by
  have ht (σ : Equiv.Perm X) : (p.factorial:ℝ) * oneRoot (k+1) f σ =
      ∑ e : Index (k+1) p ≃ X, ∑ a : X, (if rooted σ a e then (1:ℝ) else 0) * f σ a := by
    rw [sum_comm,oneRoot,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_mul,rooted_count _ _ hn]
    split <;> simp
  have hs (e : Index (k+1) p ≃ X) :
      (∑ σ, ∑ a : X, (if rooted σ a e then (1:ℝ) else 0) * f σ a) = v * p.factorial := by
    refine Eq.trans ?_ ((div_eq_iff (by positivity : (p.factorial:ℝ) ≠ 0)).mp (hv e))
    refine Eq.trans ?_ (along_sum e (fun σ => f σ (e (.inl 0))))
    refine sum_congr rfl fun σ _ => ?_
    rw [sum_eq_single_of_mem (e (.inl 0)) (mem_univ _)]
    · simp [rooted,ite_mul]
    exact fun a _ h => by simp [rooted,h.symm]
  have hc : Fintype.card (Index (k+1) p) = Fintype.card X := by simp [Index,hn]
  have he : Fintype.card (Index (k+1) p ≃ X) = (Fintype.card X).factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hc),hc]
  rw [div_eq_iff (by positivity)]
  apply mul_left_cancel₀ (show (p.factorial:ℝ) ≠ 0 by positivity)
  rw [mul_sum]
  simp_rw [ht]
  rw [sum_comm]
  simp_rw [hs]
  rw [sum_const,card_univ,he,nsmul_eq_mul]
  ring

theorem two_sum (f : Equiv.Perm X → X → X → ℝ) (hn : Fintype.card X = k+1+q)
    (hq : q = k+1+p) {v : ℝ}
    (hv : ∀ (e : Index (k+1) q ≃ X) (d : Index (k+1) p ≃ Fin q),
      (∑ τ, f (seamPerm e (seamPerm d τ)) (e (.inl 0))
        (e (.inr (d (.inl 0))))) / p.factorial = v) :
    (∑ σ, twoRoots (k+1) f σ) / (Fintype.card X).factorial = v := by
  unfold twoRoots
  refine one_sum _ hn fun e => ?_
  refine Eq.trans ?_ (one_sum (fun τ i => f (seamPerm e τ) (e (.inl 0)) (e (.inr i)))
    ((Fintype.card_fin q).trans hq) (hv e))
  rw [Fintype.card_fin]
  congr 1
  refine sum_congr rfl fun τ _ => ?_
  have ha : rooted (seamPerm e τ) (e (.inl 0)) e := ⟨rfl,fun i => by rw [carried]; rfl⟩
  have hl (i : Fin (k+1)) : (seamPerm e τ).SameCycle (e (.inl 0)) (e (.inl i)) := by
    conv_rhs => rw [ha.seat_at i]
    exact (seat (seamPerm e τ) (e (.inl 0)) i).2
  have hd (i : Fin q) : ¬(seamPerm e τ).SameCycle (e (.inl 0)) (e (.inr i)) := by
    intro h
    obtain ⟨j,hj⟩ := (seat_bijective _ _ (ha.length.symm.trans (span_eq _ _))).surjective
      ⟨e (.inr i),h⟩
    exact Sum.inl_ne_inr (e.injective ((ha.seat_at j).trans (congrArg Subtype.val hj)))
  have hr (i : Fin q) : span (seamPerm e τ) (e (.inr i)) = span τ i :=
    span_lift τ (seamPerm e τ) (fun a => e (.inr a))
      (fun _ _ h => Sum.inr.inj (e.injective h)) (fun j => by rw [carried]; rfl) i
  rw [oneRoot,← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp [hl,hd,hr,oneRoot]

end Sweep.Loops
