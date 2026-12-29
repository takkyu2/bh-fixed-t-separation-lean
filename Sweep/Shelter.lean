module

public import Sweep.OpenAnchor
public import Winding.Relay

/-! # A root occupying the two interior sections protects the voltage chart -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime
open scoped Fin.NatCast

variable {E : Type} {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

open Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}
  {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}
  {C : ℕ} {ε q δ : ℝ}

variable {V : Finset Point} {f : Point → Point}
variable [Fintype ι]

variable {L g u Z₀ m k t : ℕ} {ζ η ρ : ℝ} {α : Fin p}
  {D₀ : Toss ι → Prop}



variable {i₀ : Fin (M+1)}

structure Matched (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (C S : ℕ) (ε : ℝ) (i₀ : Fin (M+1)) : Prop where
  first : i₀.val = 1
  length : 2*(C+S) ≤ M
  forward : F.OpenSeason ℓ (ℓ.useful A) C S ε
  reverse : ∃ F' e, Twin F F' e ∧ F'.OpenSeason ℓ (ℓ.useful A) C S ε

theorem Matched.avoid (hs : Matched F ℓ A C S ε i₀) (hc : Costs ℓ M C S ε)
    (hu : Anchors ℓ A M (ε^5) U V f) :
    F.InteriorAvoid ℓ (ℓ.useful A) ε (bothPosts F ℓ.B U f i₀) := by
  obtain ⟨F',e,h,ht⟩ := hs.reverse
  exact cluster_avoid hs.first hc hu hs.length h hs.forward ht (Subset.refl _) both_on

omit [Fintype ι] in
theorem belongs.protect (h : belongs F z P c) (he : F.strip_fitTest ℓ A P c X) :
    F.strip_fitTest ℓ A {z} c X := by
  intro hX i hi
  have hf := he hX i hi
  refine ⟨hf.sound,fun x => (card_le_card ?_).trans (hf.sparse x),hf.test⟩
  intro y hy
  obtain ⟨hm,hn,hb⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hm,fun he => hn (h.absorb he),hb⟩

def sheltered (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (z : Port p N M) (c : Toss ι) :=
  ¬unsafePlot ℓ (F.strip_fitTest ℓ (ℓ.useful A) {z} c)

def promised (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (ε : ℝ) (i₀ : Fin (M+1)) (z : Port p N M) (D₀ : Toss ι → Prop) (ρ : ℝ) :=
  ∀ (U V : Finset Point) (f : Point → Point), Anchors ℓ A M (ε^5) U V f →
    (fair ι).law.event (fun c => ¬D₀ c ∧ belongs F z (bothPosts F ℓ.B U f i₀) c) ≤ ρ

theorem root_sheltered (h : Climb ℓ g u Z₀ L) (e : FineRate ℓ.b ε)
    (hs : Matched F ℓ A C S ε i₀) (hc : Costs ℓ M C S ε) (z : Port p N M) :
    promised F ℓ A ε i₀ z (sheltered F ℓ A z) ((1/8:ℝ)^ℓ.capacity) := by
  intro U V f hu
  have hp := hs.avoid hc hu
  have he : (1:ℝ) ≤ 2*(L:ℝ)^3 := by
    have hi := one_le_pow₀ h.origin (n := 3)
    linarith
  refine le_trans ?_ (plot_rate h e he (hs.forward.rare hc hp))
  apply Weighted.event_mono
  rintro c _ ⟨hn,hp⟩
  exact unsafe_mono (fun _ h' => hp.protect h') (by_contra hn)

theorem promised.both {D₁ : Toss ι → Prop} {σ : ℝ}
    (h : promised F ℓ A ε i₀ z D₀ ρ) (h' : promised F ℓ A ε i₀ z D₁ σ) :
    promised F ℓ A ε i₀ z (fun c => D₀ c ∧ D₁ c) (ρ+σ) := by
  intro U V f hu
  refine le_trans ?_ (((fair ι).law.event_or _ _).trans (add_le_add (h _ _ _ hu) (h' _ _ _ hu)))
  exact Weighted.event_mono _ fun _ _ he =>
    (not_and_or.mp he.1).imp (fun h => ⟨h,he.2⟩) (fun h => ⟨h,he.2⟩)

def interiorMask (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (z : Port p N M) (c : Toss ι) (X : Point) :=
  A X ∧ F.strip_fitTest ℓ (ℓ.useful A) {z} c X

omit [Fintype ι] in
theorem sheltered.fit (h : sheltered F ℓ A z c) (ha : ¬unsafePlot ℓ A)
    (hx : intact ℓ (interiorMask F ℓ A z c) X) :
    ℓ.useful A X ∧ ∀ i, i ≠ 0 → F.OpenRow ℓ.B ℓ.K ℓ.a {z} c i X := by
  have h' := calm_of_two ha h
  have hu := h'.left hx
  exact ⟨hu,(accepted (h'.use hx)).2 hu⟩

end Mott.Wind

