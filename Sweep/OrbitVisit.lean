module

public import Sweep.OrbitWindow

/-! # Reachability and the chance of a long cycle without a probe -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R a d b K S : ℕ}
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

variable {G₀ : ℕ → Node → Prop} {D : Node → Prop} {o w : Node} {z₀ : Port p N M}
  {h : ℝ} {f : Port p N M → ℝ}


variable {q l r j₀ a₀ : ℕ}
  {u : Occ (Site L) q} {σ : Toss ι → Wiring q} {Z₀ : Fin q ↪ Port p N M}
  [Fintype ι] [NeZero L] [NeZero m]
  {Q : Finset (Port p N M)} {w₀ : Fin q → ℝ} {t η fee cap : ℝ}

variable (h₀ : Realized B₀ B₁ e ℓ A₀ u σ C S ε P Z₀) (W : Scope ℓ m j₀ k n r l δ)
    (hP : P ⊆ Q) (ho : OnCuts Q)

open Marked

def fog (ℓ : Layout H) (j₀ n : ℕ) (A₀ : Fin m → Point → Prop) (x : Point) :=
  flag (¬ℓ.clear4 j₀ n (Cylinder.pad A₀) x)

include h₀ W hP ho

theorem unreachable (i : Fin q) :
    (fair ι).law.eval (fun c => flag (¬B₀.Reachable ℓ A₀ Q c k r (Z₀ i))) ≤
      ℓ.noise j₀ n (ε^3) + fog ℓ j₀ n A₀ (coords (place u i)) +
        ∑ v ∈ Q, flag (Near (radius ℓ j₀ n) (coords (place u i)) (B₀.homeAt v)) := by
  let F v := Near (radius ℓ j₀ n) (B₀.homeAt (Z₀ i)) (B₀.homeAt v)
  have he : ε^3 ≤ 1/2 := (pow_le_pow_left₀ h₀.both.costs.positive.le h₀.both.costs.small 3).trans
    (by norm_num)
  have hn := ℓ.noise_nonneg j₀ n (pow_nonneg h₀.both.costs.positive.le 3)
  have hu : (fair ι).law.eval (fun c => flag (¬B₀.Reachable ℓ A₀ Q c k r (Z₀ i))) ≤ 1 :=
    (fair ι).law.eval_upper (fair ι).total fun _ _ => (flag_unit _).2
  rw [← h₀.home,fog]
  by_cases ha : ℓ.clear4 j₀ n (Cylinder.pad A₀) (B₀.homeAt (Z₀ i))
  swap
  · rw [flag_one ha]
    exact hu.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left hn)
      (sum_nonneg fun _ _ => flag_nonneg _))
  by_cases hf : ∃ v ∈ Q, F v
  · obtain ⟨v,hv,hy⟩ := hf
    have hs : 1 ≤ ∑ w ∈ Q, flag (F w) :=
      (flag_one hy).ge.trans (single_le_sum (f := fun w => flag (F w))
        (fun _ _ => flag_nonneg _) hv)
    exact hu.trans (le_add_of_nonneg_of_le (add_nonneg hn (flag_nonneg _)) hs)
  have ht := Layout.noise4 ((h₀.both.larger hP ho).rare h₀.different) he W.small.height
    (W.bands.trans (Nat.pow_le_pow_right ℓ.base_pos W.small.height)) ha
  rw [Weighted.event_flag] at ht
  refine (Weighted.eval_mono _ ?_).trans (ht.trans (le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (flag_nonneg _)) (sum_nonneg fun _ _ => flag_nonneg _)))
  intro c _
  exact flag_mono fun hh => by_contra fun hu' =>
    hh (W.reach ha hu' fun v hv h => hf ⟨v,hv,h⟩)

theorem unseen (i : Fin q) (ha : 0 < a₀) :
    (fair ι).law.eval (fun c =>
      flag (Long a₀ (σ c) i ∧ ¬Live (B₀.machine.run c) Q (Z₀ i))) ≤
      (crowd u (radius ℓ j₀ n) (place u i) : ℝ) / a₀ +
        (δ + ℓ.noise j₀ n (ε^3) + fog ℓ j₀ n A₀ (coords (place u i))) := by
  have he := add_nonneg W.delta.le (ℓ.noise_nonneg j₀ n (pow_nonneg h₀.both.costs.positive.le 3))
  have hu : (fair ι).law.eval (fun c =>
      flag (Long a₀ (σ c) i ∧ ¬Live (B₀.machine.run c) Q (Z₀ i))) ≤ 1 :=
    (fair ι).law.eval_upper (fair ι).total fun _ _ => (flag_unit _).2
  have hn : 0 ≤ (crowd u (radius ℓ j₀ n) (place u i):ℝ)/a₀ := by positivity
  by_cases hh : crowd u (radius ℓ j₀ n) (place u i) ≤ a₀
  swap
  · exact hu.trans (le_add_of_le_of_nonneg ((one_le_div (by positivity)).mpr
      (Nat.cast_le.mpr (le_of_not_ge hh))) (add_nonneg he (flag_nonneg _)))
  unfold fog
  by_cases hx : ℓ.clear4 j₀ n (Cylinder.pad A₀) (coords (place u i))
  swap
  · rw [flag_one hx]
    exact hu.trans (le_add_of_nonneg_of_le hn (le_add_of_nonneg_left he))
  have ht := (h₀.both.larger hP ho).outing h₀.line h₀.different W.small W.bands W.time (h₀.cut i)
    (by rwa [h₀.home]) W.positive W.delta.le W.enough (q*m*(M+1))
  rw [Weighted.event_flag] at ht
  refine (Weighted.eval_mono _ ?_).trans (ht.trans (le_add_of_nonneg_of_le hn
    (le_add_of_nonneg_right (flag_nonneg _))))
  exact fun c _ => flag_mono fun h => ⟨h₀.goes_out c i _ (hh.trans_lt h.1),h.2⟩

end Stack
end Atlas
end Mott
