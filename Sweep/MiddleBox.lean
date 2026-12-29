module

public import Sweep.MiddleSite

/-! # An intermediate length estimate averaged over a clean geometric subbox -/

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
  (hb : Bands ℓ j₀ r) (hi : m ≤ ℓ.b^j₀) (hn₀ : 8*(r+1) ≤ n)
  (hr : 0 < r) (hd : 0 ≤ δ) (hq : ℓ.cost*2 ≤ r*δ^2)
include h hb hi hn₀ hr hd hq


omit [NeZero q] in
theorem middle_box {a : ℕ} (ha : 0 < a) {D : ℝ} (hD : 0 < D) (t : ℕ) :
    (fair ι).law.eval (fun c => (ℓ.whole L).eval (fun s =>
      Marked.count a s (place u) (σ c) - Marked.count t s (place u) (σ c)) -
      (loadFee (radius ℓ j₀ n) a D / ℓ.space) * (∑ x, (number u x:ℝ)^2)) ≤
      D * (δ + ℓ.noise j₀ n (ε^3) +
        (ℓ.fringe j₀ n + ℓ.bulk j₀ n * ℓ.vacancy4 (Cylinder.pad A₀) j₀)) +
      (↑(2*m^2*rush ℓ N M t:ℕ):ℝ) / ℓ.space := by
  rw [Weighted.eval_sub,Weighted.const_eval _ (fair ι).total,sub_le_iff_le_add,
    add_comm (_+_),← add_assoc,div_mul_eq_mul_div,Weighted.eval_swap]
  refine ((ℓ.whole L).eval_mono fun s _ => h.middle_site hb hi hn₀ hr hd hq ha hD t s).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_mul,
    Weighted.eval_add _ (fun _ => δ + ℓ.noise j₀ n (ε^3)),
    Weighted.const_eval _ (ℓ.whole_total L),Weighted.eval_swap (ℓ.whole L) (fair ι).law]
  refine add_le_add (add_le_add (whole_crowd h.zone u _ _ _ hD)
    (mul_le_mul_of_nonneg_left (add_le_add_right
      (h.zone.obscured4 (hb.height.trans ℓ.height) n (Cylinder.pad A₀)) _) hD.le))
      ((fair ι).law.eval_upper (fair ι).total (fun c _ => ?_))
  exact (seats_bound h.zone Z₀ _ u).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (h.shadow_bound t c)) ℓ.space_pos.le)

end Realized
end Stack
end Atlas
end Mott

