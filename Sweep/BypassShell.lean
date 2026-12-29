module

public import Sweep.BypassAnchor

/-! # A constant value on a shell controls every large component in its interior -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq ι] {p : ℕ}
  {D : Switches ι α} {E : Switches ι β} {Z : Fin p ↪ α} {W : Fin p ↪ β}
  {σ : Toss ι → Wiring p} {u : Toss ι → α → Fin p} {v : Toss ι → β → Fin p}
  {x y : α} {z w : β} {a b : Fin p} {i : ι} {c d : Toss ι}
  {B C P : Finset α} {A T : Finset β}

open Sweep.Chain

variable {L Q J R r M : ℕ} {s : α → Site L} {q₃ : Axis → α → ℝ} {o : Site L}
  {f : α → ℝ} {U : Finset C}


open Mott.Patch
variable {A₁ : Finset α} {h m n k : ℕ} {p₁ p₂ : Site L}

variable {H K : ℕ} {v₁ v₂ : Site L} {l : Site L → α}


theorem core_nested (D : Switches ι α) (B : Finset α) (hm : m ≤ M) :
    corePart D M B ⊆ corePart D m B := by
  intro z hz
  obtain ⟨h₀,h⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨h₀,fun C hc hC => hm.trans_lt (h C hc hC)⟩

theorem shell_inside [NeZero L] (hb : D.Built) (hc : mesh (D.run c) P = B)
    (he : oneExit D B s) (hs : Crowded s J) (hw : width K ≤ L) (hm : width K ^ 3 * J ≤ M)
    (hk : k ≤ K) (hR : K+1 ≤ R) (hf : shortHere D B s o R f)
    {e : ℝ} (ha : ∀ z ∈ corePart D M B, separation o (s z) = k → f z = e)
    (hx : x ∈ corePart D M B) (hd : separation o (s x) ≤ k) : f x = e := by
  let C := corePart D M B
  let U := C.filter fun z => separation o (s z) ≤ k ∧ f z ≠ e
  have hU : #U ≤ M := (packed_set hw hs (o := o)
    (fun z hz => (mem_filter.mp hz).2.1.trans hk)).trans hm
  have hi : sealedPart D B U := by
    refine seal_short hb he ((filter_subset _ _).trans (core_subset D M B)) ?_
    intro w z hz hy ht
    have ht' := sealed_step D hb hc ((core_isolated D hc M).all_settings hb hc) w hz hy
    have h₁ := (sep_triangle o (s z) (s (D.run w z))).trans (Nat.add_le_add_left ht _)
    have h₂ := (sep_triangle o (s (D.run w z)) (s z)).trans
      (Nat.add_le_add_left ((sep_symm _ _).trans_le ht) _)
    change D.run w z ∈ C ↔ z ∈ C at ht'
    simp only [U,mem_filter,ht']
    refine and_congr_right fun hu => ?_
    constructor
    · rintro ⟨hd,hn⟩
      have hne : separation o (s (D.run w z)) ≠ k := fun h => hn (ha _ (ht'.mpr hu) h)
      exact ⟨by omega,fun h => hn ((hf w z hz hy (by omega) ht).trans h)⟩
    rintro ⟨hd,hn⟩
    have hne : separation o (s z) ≠ k := fun h => hn (ha _ hu h)
    exact ⟨by omega,fun h => hn ((hf w z hz hy (by omega) ht).symm.trans h)⟩
  by_contra hn
  exact (mem_filter.mp hx).2 U hi (mem_filter.mpr ⟨hx,hd,hn⟩) |>.not_ge hU

omit [Fintype α] in
theorem shortHere.recenter (hf : shortHere D B s o R f)
    (h : separation o v₁ + r ≤ R) : shortHere D B s v₁ r f := by
  intro w x hx hy hd hs
  exact hf w x hx hy ((sep_triangle _ v₁ _).trans ((Nat.add_le_add_left hd _).trans h)) hs

theorem stableAnchors.join [NeZero L] (ha : stableAnchors D B s m r R p₁ p₂ H l)
    (hv : vacant p₁ p₂ H v₁) (h₁ : separation o v₁ ≤ K)
    (hf : shortHere D B s o (5*K+R) f)
    (hx : x ∈ corePart D m B) (hd : separation o (s x) ≤ K)
    (hz : farBoth p₁ p₂ (3*H) (s x)) : f x = f (l v₁) := by
  have hu : farBoth p₁ p₂ H (s x) := ⟨by have := hz.1; omega,by have := hz.2; omega⟩
  refine ((ha _ hu).2.2 x hx (by simp) _ (hf.recenter (by omega))).symm.trans ?_
  refine bypass_eq (f := fun u => f (l u)) hv hz h₁ hd ?_
  exact fun _ _ h₁ h₂ h₃ _ ht => ha.step h₁ h₂ ht (hf.recenter (Nat.add_le_add_right h₃ _))

end Mott.Wind.Resolvent
