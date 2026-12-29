module

public import Sweep.FarRoom
public import Sweep.EarlyHit

/-! # Pointwise error for replacing pin observations by a length cutoff -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512


variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet


theorem short_marked (hr : ∀ z, S.p z = r) (f : Perm α) (x : α) (n : ℕ) :
    S.law.event (fun u => x ∈ mesh f (marks u) ∧ x ∉ lasting f n) ≤ (n:ℝ)*r := by
  have hp : 0 ≤ r := by rw [← hr x,← spray_mark]; exact Weighted.event_nonneg _ _
  by_cases hh : x ∈ lasting f n
  · simp [Weighted.event,hh,Weighted.eval_const]
    positivity
  have hn := le_of_not_gt (mt mem_lasting.mpr hh)
  refine (S.law.event_union (loop f x) (fun y u => y ∈ marks u) ?_).trans ?_
  · intro u _ h
    obtain ⟨y,hy,he⟩ := mem_mesh.mp h.1
    exact ⟨y,mem_loop.mpr he.symm,hy⟩
  simp only [spray_mark,hr,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hp

def cutRisk (r : ℝ) (s : α → Site L) (Q m F N t : ℕ) :=
  (room Q (t^2):ℝ)*r + (returnFee L Q N t r + openingRisk D r s Q m F)

theorem cutoff_paid (hb : D.Built) (hf : Embedded D s q₃) (hq : Crowded s Q)
    (hm : m ≤ t^2) (ht : 1 ≤ t) (hn : window Q L ≤ 2^N) (hl : Patch.width (t^2) ≤ L)
    (hp : 0 < r) (hu : r ≤ 1/2) (x : α) (F : ℕ) :
    (blend ι (uniformPins α hp hu)).event (fun a =>
      ¬ (x ∈ kept D a ↔ x ∈ lasting (D.run a.1) (room Q (t^2)))) ≤ cutRisk D r s Q m F N t := by
  let T := uniformPins α hp hu
  let W := blend ι T
  have hr : ∀ z, T.p z = r := fun _ => rfl
  let A := fun a : Toss ι × Toss α => x ∈ kept D a ∧ x ∉ lasting (D.run a.1) (room Q (t^2))
  let E := fun a : Toss ι × Toss α => reachableFar (D.run a.1) univ s t x ∧ darkRoot D r s Q m F a x
  let H := unsafeSample D r s Q m F
  refine le_trans (b := W.event (fun a => A a ∨ (E a ∨ H a))) (W.event_mono ?_)
    ((W.event_or _ _).trans (add_le_add ?_ ((W.event_or _ _).trans
      (add_le_add (unlit_far D hb hf hm ht hn hp hu x F) (unsafe_rate D T hr hp hu s Q m F)))))
  · intro a _ h
    by_cases h₁ : x ∈ kept D a
    · exact .inl ⟨h₁,fun h₂ => h (iff_of_true h₁ h₂)⟩
    by_cases h₂ : H a
    · exact .inr (.inr h₂)
    exact .inr (.inl ⟨lasting_far hq hl (by by_contra hh; exact h (iff_of_false h₁ hh)),h₂,h₁⟩)
  unfold W
  rw [Weighted.event_flag,blend,Weighted.paired_eval]
  refine (fair ι).law.eval_upper (Coins.total _) fun c _ => ?_
  exact short_marked T hr (D.run c) x _

end Mott.Wind.Resolvent
