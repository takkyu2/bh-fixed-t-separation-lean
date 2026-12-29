module

public import Sweep.StackSection

/-! # Charging exceptional short arcs at the physical seam once per row -/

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


def toll (B₀ : Stack ι (Fin m) p N M H) (P : Finset (Port p N M))
    (Z₀ : Fin q ↪ Port p N M) (u : Occ (Site L) q) (t : ℕ) (c : Toss ι) (s : Site L) :=
  flag (number u s = 1 ∧ Z₀ (resident u s) ∈ shadow (B₀.machine.run c) (t*week m N M) P)

namespace Realized
variable (h : Realized B₀ B₁ e ℓ A₀ u σ C S ε P Z₀)
include h

omit [NeZero m] in
theorem at_home {s : Site L} (hs : number u s = 1) :
    B₀.homeAt (Z₀ (resident u s)) = coords s := by
  rw [h.home,place_resident hs]

theorem toll_pay (t : ℕ) (c : Toss ι) :
    (ℓ.whole L).eval (B₀.toll P Z₀ u t c) ≤ (↑(2*m^2*rush ℓ N M t:ℕ):ℝ) / ℓ.space := by
  let F := B₀.atlas 0
  let D := shadow (B₀.machine.run c ^ (N+1)) (t*m*(M+1)) P
  refine (Weighted.eval_mono _ ?_).trans ((h.zone.labels Z₀ D u).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (h.shadow_bound t c)) ℓ.space_pos.le))
  intro s _
  refine flag_mono fun he => ⟨he.1,rows_light F h.both.cuts (t*m) c (h.cut _) ?_⟩
  rw [Nat.mul_assoc]
  exact he.2

theorem toll_small (t : ℕ) (c : Toss ι) (hl : l ≤ ℓ.d) (hk : k ≤ l)
    (v : ℓ.Offset l k) :
    (unif (ℓ.Index l)).eval (fun i => (ℓ.small L l k v i).eval (B₀.toll P Z₀ u t c)) ≤
      ℓ.factor l k * ((↑(2*m^2*rush ℓ N M t:ℕ):ℝ) / ℓ.space) :=
  (Layout.amplify L hl hk v (f := B₀.toll P Z₀ u t c) (fun _ => flag_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (h.toll_pay t c) (ℓ.factor_nonneg _ _))

end Realized
end Stack
end Atlas
end Mott
