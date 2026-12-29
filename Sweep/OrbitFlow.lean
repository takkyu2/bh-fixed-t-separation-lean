module

public import Sweep.OrbitMix
public import Sweep.SpraySum

/-! # Conditional colouring for a fixed probe set on the full switch diagram -/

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

def source (B₀ : Stack ι (Fin m) p N M H) (P T : Finset (Port p N M)) (c : Toss ι) :=
  (plain (P ∩ T)).current B₀.clock.toBuilt (show (plain (P ∩ T)).starts ⊆ P from inter_subset_left) c

theorem source_mean (B₀ : Stack ι (Fin m) p N M H) (P T : Finset (Port p N M)) (z : Port p N M) :
    (fair ι).law.eval (fun c => (B₀.source P T c).outflow z) =
      (fair ι).law.eval fun c => sent (B₀.machine.run c) P T z := by
  have he (c) : sent (B₀.machine.run c) P T z = sent (B₀.machine.run c) P (P ∩ T) z := by
    refine congrArg flag (propext ⟨?_,?_⟩)
    · rintro ⟨i,hi,ha⟩; exact ⟨i,mem_inter.mpr ⟨ha.mem,hi⟩,ha⟩
    rintro ⟨i,hi,ha⟩; exact ⟨i,(mem_inter.mp hi).2,ha⟩
  simp_rw [he]
  exact (fair ι).tower (B₀.machine.expose P ((plain (P ∩ T)).asked B₀.machine))
    (fun c => sent (B₀.machine.run c) P (P ∩ T) z)

theorem source_pair (B₀ : Stack ι (Fin m) p N M H) (P T : Finset (Port p N M)) (c : Toss ι) :
    Together (B₀.source P T c) (B₀.source P Tᶜ c) := by
  intro z
  let D := B₀.machine
  let H₀ := D.expose P ((plain (P ∩ T)).asked D)
  let Q := (fair ι).law.given H₀ c
  have ha : (plain (P ∩ Tᶜ)).asked D = (plain (P ∩ T)).asked D := by
    ext y
    simp only [Survey.asked,mem_filter,unlocked,or_self]
  change Q.eval (fun y => sent (D.run y) P (P ∩ T) z) +
    ((fair ι).law.given (D.expose P ((plain (P ∩ Tᶜ)).asked D)) c).eval
      (fun y => sent (D.run y) P (P ∩ Tᶜ) z) = _
  rw [ha]
  change Q.eval _ + Q.eval _ = _
  rw [← Weighted.eval_add]
  refine (Q.eval_congr (g := fun _ => flag (Live (D.run c) P z)) ?_).trans
    ((Q.eval_const _).trans (by rw [show Q.total = 1 from (fair ι).total_given _ _,mul_one]))
  intro y hy
  have hs := (plain (P ∩ T)).exposure B₀.clock.toBuilt P c
  have hv := (hs.exact y |>.mp (((fair ι).law.mem_given H₀).mp hy).2).1 z
  by_cases hl : Live (D.run y) P z
  · obtain ⟨a,he⟩ := hl.arc
    rw [he.sent_eq,he.sent_eq,flag_one (hv.mp hl)]
    by_cases h : a ∈ T <;> simp [flag,he.mem,h]
  rw [sent_dead hl,sent_dead hl,flag_zero (mt hv.mpr hl),zero_add]

def response (B₀ : Stack ι (Fin m) p N M H) (P T : Finset (Port p N M))
    (c : Toss ι) (z : Port p N M) :=
  (B₀.source P T c).outflow z - (B₀.source P Tᶜ c).outflow z

theorem response_mean (B₀ : Stack ι (Fin m) p N M H) (P T : Finset (Port p N M))
    (z : Port p N M) :
    (fair ι).law.eval (fun c => B₀.response P T c z) =
      (fair ι).law.eval fun c => Spray.colour (B₀.machine.run c) P T Tᶜ z := by
  unfold response; rw [Weighted.eval_sub,source_mean,source_mean,← Weighted.eval_sub]; rfl

end Stack
end Atlas
end Mott
