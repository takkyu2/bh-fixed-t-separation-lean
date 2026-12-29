module

public import Sweep.SegmentTime
public import Sweep.SegmentLift
public import Sweep.SegmentAverage

/-! # A joint local estimate for orbit and segment profiles on real labels -/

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
variable {loc ξ : ℝ}
open Marked


open Spray in
theorem segment_test (h₀ : Realized B₀ B₁ e ℓ A₀ u σ C S ε P Z₀)
    (hs : Fits P (lift Z₀ w₀) t cap η) (hd : 0 ≤ fee) {X : ℝ} (hx : 0 ≤ X)
    (ht : ∀ Q, P ⊆ Q → OnCuts Q → ∀ T,
      (fair ι).law.eval (B₀.signal Z₀ w₀ Q T) ≤ X + fee * Q.card) :
    (fair ι).law.eval (fun c => focus (σ c) w₀) ≤
      10*(cap+1)*(X + fee * (t*(cap+1)) + η) := by
  have hu := hs.cap
  have hv := hs.rate
  have ha (c : Toss ι) := lift_focus (show 0 < week m N M by
    have := NeZero.pos m; unfold week; positivity) (h₀.section_exact c) (h₀.period c)
      (fun i j _ hl => h₀.first_return c i j hl) w₀
  refine ((fair ι).law.eval_mono (fun c _ => ha c)).trans
    (hs.average_focus (fair ι).law (fair ι).total B₀.machine.run (by positivity) ?_)
  rw [← Weighted.positive_eval]
  refine le_trans (hs.draw.law.positive.eval_mono
    (g := fun y => X + fee * (↑(marks y).card:ℝ)) ?_) ?_
  · intro y hy
    obtain ⟨h₁,h₂⟩ := hs.supported y hy
    have ho : OnCuts (marks y) := by
      intro z h
      by_cases hn : z ∈ P
      · exact h₀.both.cuts z hn
      by_cases hu : z ∈ Set.range Z₀
      · obtain ⟨i,rfl⟩ := hu; exact h₀.cut i
      exact (h₂ _ h hn (lift_away _ _ hu)).elim
    rw [signal_eq]
    exact ht _ h₁ ho _
  rw [Weighted.positive_eval,Weighted.eval_add,Weighted.const_eval _ hs.draw.total,
    Weighted.eval_mul,Fits.size_law]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hs.total_p hd) _

variable (ha : a ≤ a₀) (hw : ∀ i, |w₀ i| ≤ η) (hb : ∑ i, |w₀ i| ≤ cap)
    (hl : limited u w₀ (radius ℓ j₀ n) loc) (hf : Funds ℓ m M j₀ n a₀ cap loc η t ξ)

include h₀ W ha hw hb hl hf

theorem local_focus :
    (fair ι).law.eval (fun c => Spray.focus (σ c) w₀) ≤
      10*(cap+1)*((fair ι).law.eval (fun c => motion w₀ a a₀ (σ c)) +
        weather ℓ j₀ n A₀ u a₀ w₀ + tariff ℓ m M j₀ n r a δ cap ε loc η t ξ) := by
  have hs := Spray.fits_lift Z₀ w₀ hf.rate hf.capgood
    (fun i => (mul_le_mul_of_nonneg_left (hw i) hf.rate.le).trans hf.small) hb
    hf.enough hf.saved ((Nat.cast_le.mpr h₀.size).trans hf.reserve)
  have hn : 0 ≤ rateCost ℓ m M r a δ cap loc η :=
    add_nonneg (add_nonneg (mul_nonneg hf.capgood (unit_nonneg _ _ _ _ _))
      (mul_nonneg zero_le_two hf.price)) (mul_nonneg (Nat.cast_nonneg _) hf.tiny)
  have hp : 0 ≤ weather ℓ j₀ n A₀ u a₀ w₀ := sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (add_nonneg (by positivity) (mul_nonneg (by norm_num) (flag_nonneg _)))
  have hu : 0 ≤ fixedCost ℓ m M j₀ n δ cap ε := by
    have := W.delta
    have := hf.capgood
    have := ℓ.noise_nonneg j₀ n (pow_nonneg h₀.both.costs.positive.le 3)
    unfold fixedCost slack; positivity
  have hm := (fair ι).law.eval_nonneg fun c _ => motion_pos w₀ ha (σ c)
  exact (segment_test h₀ hs hn (add_nonneg (add_nonneg hm hp) hu)
    (fun _ hP ho => bill_all h₀ W ha hw hb hl hf hP ho)).trans_eq (by unfold tariff; ring)

end Stack
end Atlas
end Mott
