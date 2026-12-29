module

public import Sweep.TicketToll

/-! # Direct short returns from any rank to any other rank in the same box -/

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


variable {j₀ : ℕ} (a₁ a₂ : ℕ)

namespace Realized
variable (h : Realized B₀ B₁ e ℓ A₀ u σ C S ε P Z₀)
  (hb : Bands ℓ j₀ r) (hi : m ≤ ℓ.b^j₀) (hn₀ : 8*(r+1) ≤ n)
  (hr : 0 < r) (hd : 0 ≤ δ) (hq : ℓ.cost*2 ≤ r*δ^2)
include h hb hi hn₀ hr hd hq

theorem fleet_slots (s y : Site L) (t : ℕ) :
    (fair ι).law.eval (fun c => Tip.fast (u,σ c) t a₁ a₂ s y) ≤
      δ + ℓ.noise j₀ n (ε^3) + flag (Near (radius ℓ j₀ n) (coords s) (coords y)) +
      flag (¬ℓ.clear4 j₀ n (Cylinder.pad A₀) (coords s)) + (fair ι).law.eval (fun c => B₀.rankToll a₁ P Z₀ u t c s) := by
  have hp := add_nonneg hd (ℓ.noise_nonneg j₀ n (pow_nonneg h.both.costs.positive.le 3))
  have hn := (fair ι).law.eval_nonneg fun c _ => (flag_nonneg _ : 0 ≤ B₀.rankToll a₁ P Z₀ u t c s)
  have hw := (fair ι).law.eval_upper (fair ι).total
    (f := fun c => Tip.fast (u,σ c) t a₁ a₂ s y) fun c _ => (flag_unit _).2
  by_cases hx : ℓ.clear4 j₀ n (Cylinder.pad A₀) (coords s)
  swap
  · rw [flag_one hx]
    exact hw.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left
      (add_nonneg hp (flag_nonneg _))) hn)
  rw [flag_zero (not_not.mpr hx),add_zero]
  by_cases hy : Near (radius ℓ j₀ n) (coords s) (coords y)
  · rw [flag_one hy]
    exact hw.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left hp) hn)
  rw [flag_zero hy,add_zero]
  by_cases hs : a₁ < number u s ∧ a₂ < number u y
  swap
  · refine ((fair ι).law.eval_upper (fair ι).total (a := 0) ?_).trans (add_nonneg hp hn)
    intro c _
    exact (flag_zero fun he => hs ⟨he.1,he.2.1⟩).le
  have he := h.quick hb hi hn₀ hr hd hq t
    (slotAt u s a₁) (slotAt u y a₂) (by rwa [h.slot_home a₁ hs.1])
    (by rwa [h.slot_home a₁ hs.1,h.slot_home a₂ hs.2])
  have hxy : s ≠ y := by intro hsy; subst y; exact hy (Near.refl _ _)
  rw [Weighted.event_flag,Weighted.event_flag] at he
  simpa only [Tip.fast,hxy,false_or,rankToll,hs.1,hs.2,true_and] using he

variable (hl : l ≤ ℓ.d) (hk : k ≤ l)
include hl hk

theorem near_slots (i : ℓ.Index l) (v : ℓ.Offset l k) (s : Site L) (t : ℕ) :
    (fair ι).law.eval (fun c => (ℓ.small L l k v i).eval (Tip.fast (u,σ c) t a₁ a₂ s)) ≤
      δ + ℓ.noise j₀ n (ε^3) + ℓ.bulk j₀ n / (ℓ.sideAt k:ℝ)^3 +
      flag (¬ℓ.clear4 j₀ n (Cylinder.pad A₀) (coords s)) + (fair ι).law.eval (fun c => B₀.rankToll a₁ P Z₀ u t c s) := by
  have hw : (ℓ.small L l k v i).total = 1 := boxLaw_total _ _ _
  rw [Weighted.eval_swap]
  refine ((ℓ.small L l k v i).eval_mono fun y _ => h.fleet_slots a₁ a₂ hb hi hn₀ hr hd hq s y t).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_add,Weighted.const_eval _ hw,
    Weighted.const_eval _ hw,Weighted.const_eval _ hw]
  exact add_le_add_left (add_le_add_left
    (add_le_add_right (h.zone.proximity hl hk i v s j₀ n) _) _) _

theorem sudden_boxes (i : ℓ.Index l) (v w : ℓ.Offset l k) (t : ℕ) :
    (fair ι).law.eval (fun c => Tip.sudden (u,σ c) t a₁ a₂ (ℓ.small L l k v i) (ℓ.small L l k w i)) ≤
      δ + ℓ.noise j₀ n (ε^3) + ℓ.bulk j₀ n / (ℓ.sideAt k:ℝ)^3 +
      (ℓ.small L l k v i).eval (fun s => flag (¬ℓ.clear4 j₀ n (Cylinder.pad A₀) (coords s))) +
      (fair ι).law.eval (fun c => (ℓ.small L l k v i).eval (B₀.rankToll a₁ P Z₀ u t c)) := by
  have hw : (ℓ.small L l k v i).total = 1 := boxLaw_total _ _ _
  rw [show (fun c => Tip.sudden (u,σ c) t a₁ a₂ (ℓ.small L l k v i) (ℓ.small L l k w i)) =
    fun c => (ℓ.small L l k v i).eval fun s =>
      (ℓ.small L l k w i).eval (Tip.fast (u,σ c) t a₁ a₂ s) from rfl,Weighted.eval_swap]
  refine ((ℓ.small L l k v i).eval_mono
    fun s _ => h.near_slots a₁ a₂ hb hi hn₀ hr hd hq hl hk i w s t).trans_eq ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.const_eval _ hw,
    Weighted.eval_swap (ℓ.small L l k v i) (fair ι).law]

theorem sudden_bound (v w : ℓ.Offset l k) (t : ℕ) :
    (fair ι).law.eval (fun c => (unif (ℓ.Index l)).eval fun i =>
      Tip.sudden (u,σ c) t a₁ a₂ (ℓ.small L l k v i) (ℓ.small L l k w i)) ≤
      δ + ℓ.noise j₀ n (ε^3) + ℓ.bulk j₀ n / (ℓ.sideAt k:ℝ)^3 +
      ℓ.factor l k * (ℓ.fringe j₀ n + ℓ.bulk j₀ n * ℓ.vacancy4 (Cylinder.pad A₀) j₀) +
      ℓ.factor l k * ((↑(2*m^2*rush ℓ N M t:ℕ):ℝ) / ℓ.space) := by
  rw [Weighted.eval_swap]
  refine ((unif (ℓ.Index l)).eval_mono fun i _ =>
    h.sudden_boxes a₁ a₂ hb hi hn₀ hr hd hq hl hk i v w t).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.const_eval _ (unif_total _),
    Weighted.eval_swap (unif (ℓ.Index l)) (fair ι).law]
  refine add_le_add (add_le_add_right ?_ _) ((fair ι).law.eval_upper (fair ι).total
    (fun c _ => h.rank_small a₁ t c hl hk v))
  refine (Layout.amplify L hl hk v (fun _ => flag_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_left (h.zone.obscured4 (hb.height.trans ℓ.height) n (Cylinder.pad A₀))
    (ℓ.factor_nonneg _ _)

end Realized
end Stack
end Atlas
end Mott
