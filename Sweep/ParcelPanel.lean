module

public import Sweep.ParcelField

/-! # The large comparison and a new comparison within each cell -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}

variable {H m M l N : ℕ} {ℓ : Layout H} {A₀ : Fin m → Point → Prop}
  {D ε : ℝ} {T : Plan}
open Atlas.Stack
variable {κ C₀ S n h : ℕ} {Y : Weighted (Tip (Site L) p)}
  {U : Plan} {he : n ≤ l}

theorem Plan.mean_bound {Ω : Type} {Q : Weighted Ω} (hq : Q.total = 1) (f : Ω → ℝ)
    (T : Plan) (ℓ : Layout H) (m M C a : ℕ) (ε : ℝ) :
    Q.eval (fun x => T.bound ℓ m M C a ε (f x)) = T.bound ℓ m M C a ε (Q.eval f) := by
  simp only [Plan.bound,Weighted.eval_add,Weighted.eval_mul,Q.const_eval hq]

theorem Fit.crop (hf : Fit T (ℓ.resize he) m M C k) (i : ℓ.Index l) :
    Fit T (ℓ.crop he i) m M C k := by
  obtain ⟨⟨⟨h₁,h₂,h₃,h₄,h₅⟩,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅⟩,
    ⟨h₁₆,h₁₇,h₁₈,h₁₉,h₂₀,h₂₁,h₂₂,h₂₃,h₂₄⟩⟩ := hf
  exact ⟨⟨⟨h₁,h₂,h₃,h₄,h₅⟩,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅⟩,
    ⟨h₁₆,h₁₇,h₁₈,h₁₉,h₂₀,h₂₁,h₂₂,h₂₃,h₂₄⟩⟩

theorem panel_outer (P : StackPanel ℓ κ N M C₀ S ε D Y)
    (hf : Fit T ℓ (κ+1) M C k) (hc : 0 < C) (ha : a ≤ k) (θ : ℝ)
    (hl : l ≤ ℓ.d) (hη : 1/(ℓ.sideAt l:ℝ)^3 ≤ T.η) :
    Y.eval (field T ℓ l C a k θ) ≤
      T.bound ℓ (κ+1) M C a ε (ℓ.risk T.j D (ε^3)) := by
  refine (P.apply _ (fun A => T.bound ℓ (κ+1) M C a ε (ℓ.vacancy4 (Cylinder.pad A) T.j))
    (fun _ {_} _ _ {_} {_} {_} {_} {_} {_} h => field_bound h hf hc ha θ hl hη)).trans ?_
  rw [Plan.mean_bound P.mass]
  exact Plan.bound_mono (P.fraction T.j hf.scope.small.height) _ _ _ _ _ _ _

def inner (T : Plan) (ℓ : Layout H) (he : n ≤ l) (h C a k : ℕ) (θ : ℝ) (q : Tip (Site L) p) :=
  (unif (ℓ.Index l)).eval fun i => field T (ℓ.crop he i) h C a k θ q

theorem panel_inner (P : StackPanel ℓ κ N M C₀ S ε D Y)
    (hf : Fit T (ℓ.resize he) (κ+1) M C k) (hc : 0 < C) (ha : a ≤ k) (θ : ℝ)
    (hl : l ≤ ℓ.d) (hh : h ≤ l) (hj : T.j ≤ ℓ.n) (ht : upperLoss ℓ.b l n 1 (ε^15) ≤ ε^15)
    (hη : 1/(ℓ.sideAt h:ℝ)^3 ≤ T.η) :
    Y.eval (inner T ℓ he h C a k θ) ≤
      T.bound (ℓ.resize he) (κ+1) M C a ε (ℓ.risk T.j D (ε^3)) := by
  refine (P.apply _ (fun A => T.bound (ℓ.resize he) (κ+1) M C a ε
    (ℓ.vacancy4 (Cylinder.pad A) T.j)) ?_).trans ?_
  swap
  · rw [Plan.mean_bound P.mass]
    exact Plan.bound_mono (P.fraction T.j hj) _ _ _ _ _ _ _
  intro A ι _ _ B₀ B₁ u σ e Q hr
  unfold inner
  rw [Weighted.eval_swap]
  refine le_trans ?_ (Plan.bound_mono (P.zone.vacancy_crop hl he A
    (hf.scope.small.height.trans he)) T (ℓ.resize he) (κ+1) M C a ε)
  rw [← Plan.mean_bound (unif_total _)]
  refine (unif _).eval_mono fun i _ => ?_
  obtain ⟨Q',hr'⟩ := hr.crop hl he ht i
  exact field_bound hr' (hf.crop i) hc ha θ hh hη

end Mott.Profile
