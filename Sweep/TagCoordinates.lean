module

public import Sweep.DecoratedTrace
public import Sweep.CycleDisintegration

/-! # Splitting labeled configurations and their one-step energy and hopping rate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Sweep.Loops
variable {S : Type} [Fintype S] [DecidableEq S] {k p n m N K : ℕ}
    {B : Matrix S S ℝ} {t h w : ℝ}

def bundle (S : Type) (e : Index k p ≃ Fin N) :
    Config S k × Config S p ≃ Config S N where
  toFun a := Sum.elim a.1 a.2 ∘ e.symm
  invFun x := (fun i => x (e (.inl i)),fun j => x (e (.inr j)))
  left_inv := by intro a; simp
  right_inv := by
    intro x; funext l
    obtain ⟨i|j,rfl⟩ := e.surjective l <;> simp

omit [Fintype S] [DecidableEq S] in
@[simp] theorem bundle_at (e : Index k p ≃ Fin N) (a : Config S k) (x : Config S p)
    (i : Index k p) : bundle S e (a,x) (e i) = Sum.elim a x i := by simp [bundle]

theorem add_counts (e : Index k p ≃ Fin N) (a : Config S k) (x : Config S p) (z : S) :
    number (occupation (bundle S e (a,x))) z =
      number (occupation a) z + number (occupation x) z := by
  rw [number_eq_sum,← Equiv.sum_comp e]
  rw [Fintype.sum_sum_type,number_eq_sum,number_eq_sum]
  simp only [bundle_at,Sum.elim_inl,Sum.elim_inr]

def price (u : S → ℕ) (a : Config S k) :=
  potential (occupation a) + ∑ z, (number (occupation a) z:ℝ) * u z

theorem split_energy (e : Index k p ≃ Fin N) (a : Config S k) (x : Config S p) (h : ℝ) :
    diagonalEnergy h (occupation (bundle S e (a,x))) =
      diagonalEnergy h (occupation x) + price (occupation x).val a - (1/2+h)*k := by
  have hn : N = k+p := by simpa [Index] using (Fintype.card_congr e).symm
  have hv : potential (occupation (bundle S e (a,x))) =
      potential (occupation x) + price (occupation x).val a := by
    unfold price potential
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [add_counts,Nat.cast_add]
    change _ = _ + (_ + _ * (number (occupation x) z:ℝ))
    ring
  rw [diagonalEnergy_eq,diagonalEnergy_eq,hv,show (N:ℝ) = k+p by exact_mod_cast hn]
  ring

omit [Fintype S] in
theorem split_hop (e : Index k p ≃ Fin N) (a b : Config S k) (x y : Config S p)
    (B : Matrix S S ℝ) (t : ℝ) :
    parallelStep N B t (bundle S e (a,x)) (bundle S e (b,y)) =
      parallelStep k B t a b * parallelStep p B t x y := by
  rw [parallelStep,of_apply,← Equiv.prod_comp e]
  rw [Fintype.prod_sum_type]
  simp only [bundle_at,Sum.elim_inl,Sum.elim_inr,parallelStep,of_apply]

end Mott.Tags

