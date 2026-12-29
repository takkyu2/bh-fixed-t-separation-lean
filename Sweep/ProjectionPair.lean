module

public import Sweep.ChoiceShift

/-! # A score increment controls signs on every displaced smaller window -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 250000000000

variable {d₀ b j C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {x : Scene τ L K n m d}

variable {hd : width R ≤ L} {q : ℕ} {B : ℝ} {f : Spatial.Survey R K n m → ℝ}

open Spatial.Bands

open Weighted
variable {W : Weighted (Spatial.Survey R K n m)} {G : Root τ L K n m d → Prop}
  {hd₁ : width k ≤ L} {hd₂ : width D ≤ L} {F : Root τ L K n m d → ℝ}
  {δ ε : ℝ}


abbrev partLaw (G : Root τ L K n m d → Prop) (hd : width R ≤ L) :=
  (P.root n).sectionAt (record hd) G

omit [DecidableEq τ] in
theorem slide_dom {x : Root τ L K n m d} (hx : x ∈ (P.root n).dom) (v : Site L) :
    slid v x ∈ (P.root n).dom := by
  obtain ⟨u,x⟩ := x
  simp only [root,rooted,Weighted.paired,mem_joint,slid] at *
  exact ⟨mem_univ _,hx.2⟩

omit [DecidableEq τ] in
theorem slide_eval (F : Root τ L K n m d → ℝ) (u : Site L) :
    (P.root n).eval (fun x => F (slid u x)) = (P.root n).eval F := P.shifted F u

omit [DecidableEq τ] in
theorem predict_at (h : Panel (P.root n) (record hd) G W)
    (hg : (P.root n).event (fun x => ¬G x) ≤ ε)
    (hB : 0 ≤ B) (hb : ∀ x ∈ (P.root n).dom, |F x| ≤ B)
    (hk : k ≤ D) (hs : separation 0 u + R ≤ D) (hd' : 0 ≤ δ)
    (hc : (P.root n).score (record hd₂) F - (P.root n).score (record hd₁) F ≤ δ^2) :
    W.eval (fun z => |(P.partLaw G hd z).eval (fun x =>
      F (slid u x) - (P.root n).forecast (record hd₁) F (slid u x))|) ≤ δ + 2*B*ε := by
  refine h.dual hg (by positivity : 0 ≤ 2*B) ?_ ?_
  · intro x hx
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hb _ (P.slide_dom hx u))
      (labelMean_bound (record hd₁) hB hb _))
  intro g h₁ h₂
  rw [← P.slide_eval _ (-u)]
  simp only [slid,neg_add_cancel_right,Prod.mk.eta]
  have he : sees (record hd₂) (fun x => g (slid (-u) x)) := by
    intro x y hz
    exact h₁ (nested_record hd hd₂ (u:=-u) (by rwa [negative_length]) hz)
  exact weak_price (P.normal _) F (nested hd₁ hd₂ hk) he
    (fun x hx => h₂ _ (P.slide_dom hx _)) hd' hc

end Mott.Scene.Trial
