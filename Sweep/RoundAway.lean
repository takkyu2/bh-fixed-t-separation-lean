module

public import Sweep.Crowd
public import Sweep.StackPanel

/-! # Lifting a backward orbit segment and distinguishing packed roots from excursions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}



open Cylinder

namespace Stack
variable {B₀ B₁ : Stack ι (Fin m) p N M H} {e : Perm (Port p N M)}
  {A₀ : Fin m → Point → Prop} {ε δ : ℝ} {V : Finset Node} {j : Fin m}


variable {q l r : ℕ}
  {u : Occ (Site L) q} {σ : Toss ι → Wiring q} {Z₀ : Fin q ↪ Port p N M}
  [Fintype ι] [NeZero L] [NeZero m] [NeZero q]


variable {j₀ : ℕ}

open Marked

namespace Realized
variable (h : Realized B₀ B₁ e ℓ A₀ u σ C S ε P Z₀)
include h

omit [NeZero q] [NeZero m] in
theorem back_period (c : Toss ι) (a : Fin q) (l : ℕ) :
    back (B₀.machine.run c) (Z₀ a) (l*week m N M) =
      Z₀ (((σ c)⁻¹ ^ l) a) := by
  induction l generalizing a with
  | zero => simp
  | succ l ih =>
    rw [Nat.succ_mul,add_comm,back_add]
    have he : back (B₀.machine.run c) (Z₀ a) (week m N M) = Z₀ ((σ c)⁻¹ a) := by
      apply ((B₀.machine.run c) ^ week m N M).injective
      rw [h.period,← Perm.mul_apply,mul_inv_cancel,Perm.one_apply,back,show (B₀.machine.run c).symm =
        (B₀.machine.run c)⁻¹ from rfl,inv_pow,← Perm.mul_apply,mul_inv_cancel,Perm.one_apply]
    rw [he,ih,pow_succ,Perm.mul_apply]

omit [NeZero q] [NeZero m] in
theorem goes_out (c : Toss ι) (i : Fin q) (R : ℕ)
    (hk : crowd u R (place u i) < (orbit (σ c) i).card) :
    travels (B₀.machine.run c) (Z₀ i) (q*m*(M+1))
      (fun v => ¬Near R (B₀.homeAt (Z₀ i)) (B₀.homeAt v)) := by
  have hf : ∃ j ∈ orbit (σ c) i, ¬Near R (coords (place u i)) (coords (place u j)) := by
    by_contra! he
    rw [crowd_eq] at hk
    exact hk.not_ge (card_le_card (fun a ha => mem_filter.mpr ⟨mem_univ _,he a ha⟩))
  obtain ⟨j,hj,hf⟩ := hf
  have hh : ((σ c)⁻¹).SameCycle i j := Perm.sameCycle_inv.mpr (mem_orbit.mp hj)
  obtain ⟨d,hd,he,_⟩ := orbit_distance hh
  have he' : d ≤ q := hd.le.trans (by simpa using card_le_univ (orbit (σ c)⁻¹ i))
  refine ⟨d*m*(M+1),Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he'),?_⟩
  rw [show d*m*(M+1)*(N+1) = d*week m N M by unfold week; ring,h.back_period,he]
  dsimp only
  rw [h.home,h.home]
  exact hf

end Realized
end Stack
end Atlas
end Mott

