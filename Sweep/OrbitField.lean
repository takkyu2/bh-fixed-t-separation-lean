module

public import Sweep.OrbitFlow

/-! # A simultaneous approximation to the conditional probe response -/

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


variable [Fintype ι] (I : Current (plain T) B₀.machine P c)
  {r : ℕ} {a₀ : Fin r → Node}
variable (ht : T ⊆ P) (hp : OnCuts P) (hf : B₀.Passage ℓ A₀)
  (hw : 33*ℓ.B ≤ H) (hm : 0 < M) (hsq : B₀.OrderedTags)
  (hk : k+1 ≤ ℓ.d) (hg : Spacious ℓ m M k r P.card δ)
  (hx : B₀.Window ℓ A₀ P c k r x)


theorem response_abs (B₀ : Stack ι (Fin m) p N M H)
    (P T : Finset (Port p N M)) (c : Toss ι) (z : Port p N M) :
    |B₀.response P T c z| ≤ 1 :=
  abs_le.mpr ⟨by unfold response; linarith only [(B₀.source P T c).out_unit z |>.1,
    (B₀.source P Tᶜ c).out_unit z |>.2],
    by unfold response; linarith only [(B₀.source P T c).out_unit z |>.2,
    (B₀.source P Tᶜ c).out_unit z |>.1]⟩

include hp hf hw hm hsq hk hg in
theorem field (j : Fin m) (T : Finset (Port p N M)) (c : Toss ι) :
    ∃ a : ℝ, |a| ≤ 1 ∧ ∀ v, |B₀.response P T c v - a * flag (Live (B₀.machine.run c) P v)| ≤
      2 * slack m M δ + 2 * flag (¬B₀.Reachable ℓ A₀ P c k r v) := by
  let I := B₀.source P T c
  let J := B₀.source P Tᶜ c
  let b := tone ℓ A₀ I j (Fin.last M)
  let d := tone ℓ A₀ J j (Fin.last M)
  have ht := B₀.source_pair P T c
  have hv : 0 ≤ b ∧ b + d ≤ 1 := tone_mass I J ht j _
  have hu : 0 ≤ d := (tone_mass J I (fun v => (add_comm _ _).trans (ht v)) j
    (Fin.last M) (A₀ := A₀) (ℓ := ℓ)).1
  have hd := hg.nonneg
  have ha : |2*b-1| ≤ 1 := abs_le.mpr ⟨by linarith only [hv.1],by linarith only [hv.2,hu]⟩
  have hs : 0 ≤ slack m M δ := by unfold slack; positivity
  refine ⟨2*b-1,ha,fun v => ?_⟩
  by_cases he : B₀.Reachable ℓ A₀ P c k r v
  · rw [flag_zero (not_not.mpr he),mul_zero,add_zero]
    have h₁ : I.outflow v ≤ b + slack m M δ :=
      distant I inter_subset_left hp hf hw hm hsq hk hg he j
    have h₂ : J.outflow v ≤ d + slack m M δ :=
      distant J inter_subset_left hp hf hw hm hsq hk hg he j
    have hh : I.outflow v + J.outflow v = flag (Live (B₀.machine.run c) P v) := ht v
    change |I.outflow v - J.outflow v - _| ≤ _
    by_cases hl : Live (B₀.machine.run c) P v
    · rw [flag_one hl] at hh ⊢
      exact abs_le.mpr ⟨by linarith only [hh,h₂,hv.2],by linarith only [hh,h₁]⟩
    rw [flag_zero hl] at hh ⊢
    exact abs_le.mpr ⟨by linarith only [hh,(I.out_unit v).1,hs],
      by linarith only [hh,(J.out_unit v).1,hs]⟩
  rw [flag_one he,mul_one]
  have h₁ : |(2*b-1) * flag (Live (B₀.machine.run c) P v)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (flag_nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (flag_unit _).2).trans ha
  exact (abs_sub _ _).trans (by linarith only [h₁,B₀.response_abs P T c v,hs])

end Stack
end Atlas
end Mott
