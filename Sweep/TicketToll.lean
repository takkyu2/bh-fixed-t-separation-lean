module

public import Sweep.StackToll
public import Sweep.TicketLoss

/-! # Cost of saving both directions of the wired path from a specified rank -/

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


def rankToll (a₁ : ℕ) (B₀ : Stack ι (Fin m) p N M H) (P : Finset (Port p N M))
    (Z₀ : Fin q ↪ Port p N M) (u : Occ (Site L) q) (t : ℕ) (c : Toss ι) (s : Site L) :=
  flag (a₁ < number u s ∧ Z₀ (slotAt u s a₁) ∈ shadow (B₀.machine.run c) (t*week m N M) P)

namespace Realized
variable (h : Realized B₀ B₁ e ℓ A₀ u σ C S ε P Z₀)
include h

variable (a₁ : ℕ)

omit [NeZero m] in
theorem slot_home {s : Site L} (hs : a₁ < number u s) :
    B₀.homeAt (Z₀ (slotAt u s a₁)) = coords s := by
  rw [h.home,place_slotAt hs]

theorem rank_pay (t : ℕ) (c : Toss ι) :
    (ℓ.whole L).eval (B₀.rankToll a₁ P Z₀ u t c) ≤ (↑(2*m^2*rush ℓ N M t:ℕ):ℝ) / ℓ.space := by
  let F := B₀.atlas 0
  let D := shadow (B₀.machine.run c ^ (N+1)) (t*m*(M+1)) P
  refine (Weighted.eval_mono _ ?_).trans ((Marked.seats_bound h.zone Z₀ D u).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (h.shadow_bound t c)) ℓ.space_pos.le))
  intro s _
  by_cases he : a₁ < number u s
  · have hv : slotAt u s a₁ ∈ Marked.seatsAt u s :=
      mem_filter.mpr ⟨mem_univ _,place_slotAt he⟩
    refine le_trans ?_ (single_le_sum (f := fun i => flag (Z₀ i ∈ D))
      (fun _ _ => flag_nonneg _) hv)
    refine flag_mono fun ht => rows_light F h.both.cuts (t*m) c (h.cut _) ?_
    rw [Nat.mul_assoc]
    exact ht.2
  rw [rankToll,flag_zero (fun ht => he ht.1)]
  exact sum_nonneg fun _ _ => flag_nonneg _

theorem rank_small (t : ℕ) (c : Toss ι) (hl : l ≤ ℓ.d) (hk : k ≤ l)
    (v : ℓ.Offset l k) :
    (unif (ℓ.Index l)).eval (fun i => (ℓ.small L l k v i).eval (B₀.rankToll a₁ P Z₀ u t c)) ≤
      ℓ.factor l k * ((↑(2*m^2*rush ℓ N M t:ℕ):ℝ) / ℓ.space) :=
  (Layout.amplify L hl hk v (f := B₀.rankToll a₁ P Z₀ u t c) (fun _ => flag_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (h.rank_pay a₁ t c) (ℓ.factor_nonneg _ _))

end Realized
end Stack
end Atlas
end Mott
