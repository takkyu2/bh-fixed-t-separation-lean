module

public import Sweep.OpenHarvest

/-! # Simultaneous avoidance of two clusters on opposite interior sections -/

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


variable {V : Finset Point} {f : Point → Point} {i₀ : Fin (M+1)}
  {F' : Atlas ι p N M H} {e : Perm (Port p N M)}

theorem posts_exchange (h : Twin F F' e) (hi : i₀.val = 1)
    (hp : bothPosts F ℓ.B U f i₀ ⊆ P) : bothPosts F' ℓ.B U f i₀ ⊆ P.image e := by
  have hn : i₀ ≠ 0 := by rintro rfl; simp at hi
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨_,hp (mem_union_right _ (mem_image_of_mem (F.mark (-i₀)) hx)),?_⟩
    rw [Atlas.mark,h.inside _ (neg_ne_zero.mpr hn),neg_neg,Atlas.mark,h.names]
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  refine mem_image.mpr ⟨_,hp (mem_union_left _ (mem_image_of_mem (F.mark i₀) hx)),?_⟩
  rw [Atlas.mark,h.inside _ hn,Atlas.mark,h.names]

variable [Fintype ι]

theorem cluster_avoid (hi₀ : i₀.val = 1) (hc : Costs ℓ M C S ε) (hu : Anchors ℓ A M (ε^5) U V f)
    (hb : 2*(C+S) ≤ M) (h : Twin F F' e)
    (hf : F.OpenSeason ℓ (ℓ.useful A) C S ε) (hr : F'.OpenSeason ℓ (ℓ.useful A) C S ε)
    (he : bothPosts F ℓ.B U f i₀ ⊆ P) (hp : OnCuts P) :
    F.InteriorAvoid ℓ (ℓ.useful A) ε P := by
  induction hn : (univ \ P).card using Nat.strong_induction_on generalizing F F' e P with
  | ind n ih =>
    have bound {D D' : Atlas ι p N M H} {w : Perm (Port p N M)}
        {Q R : Finset (Port p N M)} (ht : Twin D D' w)
        (h₁ : D.OpenSeason ℓ (ℓ.useful A) C S ε) (h₂ : D'.OpenSeason ℓ (ℓ.useful A) C S ε)
        (hm : bothPosts D ℓ.B U f i₀ ⊆ Q) (hq : OnCuts Q) (hs : (univ \ Q).card = n)
        (hR : D.Trial ℓ (ℓ.useful A) R) (hl : Late C S R) (hd : Disjoint R Q) :
        (fair ι).law.event (fun c => ∀ z ∈ R, ¬ Live (D.machine.run c) Q z) ≤ ε^R.card := by
      rcases eq_empty_or_nonempty R with rfl|hne
      · rw [card_empty,pow_zero]; exact ((fair ι).law.event_le _).trans_eq (fair ι).total
      have hsub : univ \ (R ∪ Q) ⊂ univ \ Q := by
        refine ⟨sdiff_subset_sdiff (subset_refl _) subset_union_right,?_⟩
        obtain ⟨a,ha⟩ := hne
        intro hw
        exact (mem_sdiff.mp (hw (mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hd ha⟩))).2
          (mem_union_left _ ha)
      have hq' := union_cuts hR.oncuts hq
      have hi := ih _ ((card_lt_card hsub).trans_eq hs) ht h₁ h₂ (hm.trans subset_union_right) hq' rfl
      exact D.machine.avoid (fair _) hd hc.positive (open_mean_return h₁ hc hu hR hl hi₀ hq'
        ((subset_union_left.trans hm).trans subset_union_right)
        (Disjoint.mono_right (subset_union_left.trans hm) hd) hi subset_union_left)
    intro T ht hi hd
    let V := T.filter fun z => C+S < z.1.1.val
    let R := T.filter fun z => ¬ C+S < z.1.1.val
    have hV : V ⊆ T := filter_subset _ _
    have hR : R ⊆ T := filter_subset _ _
    have hsum : V.card + R.card = T.card := card_filter_add_card_filter_not _
    have hε := hc.positive.le
    have hε' : ε ≤ 1 := by linarith [hc.small]
    by_cases hL : (T.card+1)/2 ≤ V.card
    · have hl : Late C S V := fun _ hz => (mem_filter.mp hz).2
      exact ((fair ι).law.event_mono (fun _ _ hh z hz => hh z (hV hz))).trans
        ((bound h hf hr he hp hn (ht.sub hV) hl (Disjoint.mono_left hV hd)).trans
          (pow_le_pow_of_le_one hε hε' hL))
    have hq : (univ \ P.image e).card = n := by
      rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ e.injective,
        ← card_sdiff_of_subset (subset_univ _),hn]
    have hI : InStrip R := fun _ hz => hi _ (hR hz)
    have hl := h.late (ht.sub hR) hI hb (fun _ hz => le_of_not_gt (mem_filter.mp hz).2)
    have hD : Disjoint (R.image e) (P.image e) := by
      refine disjoint_left.mpr fun v hv hw => ?_
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      obtain ⟨u,hu,huz⟩ := mem_image.mp hw
      exact disjoint_left.mp hd (hR hz) (e.injective huz ▸ hu)
    refine ((fair ι).law.event_mono ?_).trans
      ((bound h.symm hr hf (posts_exchange h hi₀ he) (h.cuts hp) hq (h.trial (ht.sub hR) hI) hl hD).trans
        (pow_le_pow_of_le_one hε hε' ?_))
    · intro c _ hh v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact fun hl => hh z (hR hz) ((h.live _ _).mp hl)
    rw [card_image_of_injective _ e.injective]
    omega

end Mott.Wind
