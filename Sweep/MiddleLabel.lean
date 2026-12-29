module

public import Sweep.RoundAway

/-! # The intermediate cycle window for one actual particle label -/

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
theorem middle_label {a : ℕ} (ha : 0 < a) (t : ℕ) (i : Fin q) :
    (fair ι).law.eval (fun c => flag (Long a (σ c) i) - flag (Long t (σ c) i)) ≤
      (crowd u (radius ℓ j₀ n) (place u i) : ℝ) / a +
      (δ + ℓ.noise j₀ n (ε^3) + flag (¬ℓ.clear4 j₀ n (Cylinder.pad A₀) (coords (place u i)))) +
      (fair ι).law.eval (fun c =>
        flag (Z₀ i ∈ shadow (B₀.machine.run c ^ (N+1)) (t*m*(M+1)) P)) := by
  let T := (fair ι).law
  let R := radius ℓ j₀ n
  let E := fun c => Long a (σ c) i ∧ ¬Long t (σ c) i
  let F := fun c => Z₀ i ∈ shadow (B₀.machine.run c ^ (N+1)) (t*m*(M+1)) P
  have hp := add_nonneg hd (ℓ.noise_nonneg j₀ n (pow_nonneg h.both.costs.positive.le 3))
  have hu : T.event E ≤ 1 := by
    rw [Weighted.event_flag]
    exact T.eval_upper (fair ι).total fun _ _ => (flag_unit _).2
  have hf : 0 ≤ T.event F := by rw [Weighted.event_flag]; exact T.eval_nonneg fun _ _ => flag_nonneg _
  have hn : 0 ≤ (crowd u R (place u i):ℝ) / a := by positivity
  have he : (fair ι).law.eval (fun c => flag (Long a (σ c) i) - flag (Long t (σ c) i)) ≤
      T.event E := by
    rw [Weighted.event_flag]
    apply Weighted.eval_mono
    intro c _
    by_cases ht : Long t (σ c) i
    · rw [flag_one ht]; exact (sub_nonpos.mpr (flag_unit _).2).trans (flag_nonneg _)
    simp [E,ht,flag]
  refine he.trans ?_
  rw [← Weighted.event_flag]
  by_cases hk : crowd u R (place u i) ≤ a
  swap
  · have hw : 1 ≤ (crowd u R (place u i):ℝ) / a :=
      (one_le_div (by positivity)).mpr (Nat.cast_le.mpr (le_of_not_ge hk))
    exact hu.trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hw
      (add_nonneg hp (flag_nonneg _))) hf)
  by_cases hx : ℓ.clear4 j₀ n (Cylinder.pad A₀) (coords (place u i))
  swap
  · rw [flag_one hx]
    exact hu.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left
      (add_nonneg hn hp) |>.trans_eq (add_assoc _ _ _)) hf)
  rw [flag_zero (not_not.mpr hx),add_zero]
  have hh := h.both.outing h.line h.different hb hi hn₀ (h.cut i)
    (by rwa [h.home]) hr hd hq (q*m*(M+1))
  refine (Weighted.event_mono _ ?_).trans (((fair ι).law.event_or _ _).trans
    (add_le_add_left (hh.trans (le_add_of_nonneg_left hn)) _))
  intro c _ hc
  refine or_iff_not_imp_right.mpr fun hy => ⟨h.goes_out c i _ (hk.trans_lt hc.1),fun hl => hy ?_⟩
  apply rows_light (B₀.atlas 0) h.both.cuts (t*m) c (h.cut i)
  rw [Nat.mul_assoc]
  exact live_short (u := Z₀) (h.period c) (by have := NeZero.pos m; positivity) hl (le_of_not_gt hc.2)

end Realized
end Stack
end Atlas
end Mott

