module

public import Sweep.SpraySection
public import Sweep.OrbitField

/-! # From all conditioned probe placements to squared physical cycle occupations -/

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

variable {G₀ : ℕ → Node → Prop} {D : Node → Prop} {o w : Node} {z₀ : Port p N M}
  {h : ℝ} {f : Port p N M → ℝ}

variable [Fintype ι] {q : ℕ} {σ : Toss ι → Wiring q} {Z₀ : Fin q ↪ Port p N M}
  {w₀ : Fin q → ℝ} {t η fee cap : ℝ} {Q : Finset (Port p N M)}

open Spray

def signal (B₀ : Stack ι (Fin m) p N M H) (Z₀ : Fin q ↪ Port p N M)
    (w₀ : Fin q → ℝ) (Q T : Finset (Port p N M)) (c : Toss ι) :=
  ∑ i, w₀ i * B₀.response Q T c (Z₀ i)

theorem signal_eq (B₀ : Stack ι (Fin m) p N M H)
    (Z₀ : Fin q ↪ Port p N M) (w₀ : Fin q → ℝ) (y : Toss (Port p N M)) :
    (fair ι).law.eval (fun c => Fits.test (lift Z₀ w₀) (B₀.machine.run c) y) =
      (fair ι).law.eval (B₀.signal Z₀ w₀ (marks y) (red (lift Z₀ w₀))) := by
  let T := red (lift Z₀ w₀)
  have he c : Fits.test (lift Z₀ w₀) (B₀.machine.run c) y =
      ∑ i, w₀ i * colour (B₀.machine.run c) (marks y) T Tᶜ (Z₀ i) :=
    lift_mul _ _ (colour _ _ _ _)
  simp only [he]
  unfold signal
  rw [Weighted.eval_sum _ univ (fun i c => w₀ i * colour (B₀.machine.run c) (marks y) T Tᶜ (Z₀ i)),
    Weighted.eval_sum _ univ (fun i c => w₀ i * B₀.response (marks y) T c (Z₀ i))]
  exact sum_congr rfl fun i _ => by rw [Weighted.eval_mul,Weighted.eval_mul,response_mean]

theorem test_bound (he : ∀ c, SectionOf (B₀.machine.run c) (σ c) Z₀)
    (hz : ∀ i, (Z₀ i).1.2 = 0) (hp : OnCuts P)
    (hs : Fits P (lift Z₀ w₀) t cap η) (hd : 0 ≤ fee) {X : ℝ} (hx : 0 ≤ X)
    (ht : ∀ Q, P ⊆ Q → OnCuts Q → ∀ T,
      (fair ι).law.eval (B₀.signal Z₀ w₀ Q T) ≤ X + fee * Q.card) :
    (fair ι).law.eval (fun c => squares (orbit (σ c)) w₀) ≤
      10*(cap+1)*(X + fee * (t*(cap+1)) + η) := by
  have hu := hs.cap
  have hv := hs.rate
  simp_rw [← lift_squares Z₀ w₀ (he _)]
  refine hs.average (fair ι).law (fair ι).total B₀.machine.run (by positivity) ?_
  rw [← Weighted.positive_eval]
  refine le_trans (hs.draw.law.positive.eval_mono
    (g := fun y => X + fee * (↑(marks y).card:ℝ)) ?_) ?_
  · intro y hy
    obtain ⟨h₁,h₂⟩ := hs.supported y hy
    have ho : OnCuts (marks y) := by
      intro z h
      by_cases hn : z ∈ P
      · exact hp z hn
      by_cases hu : z ∈ Set.range Z₀
      · obtain ⟨i,rfl⟩ := hu; exact hz i
      exact (h₂ _ h hn (lift_away _ _ hu)).elim
    rw [signal_eq]
    exact ht _ h₁ ho _
  rw [Weighted.positive_eval,Weighted.eval_add,Weighted.const_eval _ hs.draw.total,
    Weighted.eval_mul,Fits.size_law]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hs.total_p hd) _

end Stack
end Atlas
end Mott
