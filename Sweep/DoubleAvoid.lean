module

public import Sweep.Twins

/-! # Mutual avoidance by conditioning on the larger direction -/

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

variable {ε q δ : ℝ}

variable {V : Finset Point}

variable {F' : Atlas ι p N M H} {e : Perm (Port p N M)}


variable [Fintype ι]

def Both (F F' : Atlas ι p N M H) (e : Perm (Port p N M))
    (U : Finset Point) (P : Finset (Port p N M)) :=
  F.pins U ⊆ P ∧ F'.pins U ⊆ P.image e

omit [Fintype ι] in
theorem Both.flip (h : Both F F' e U P) : Both F' F e⁻¹ U (P.image e) :=
  ⟨h.2, fun z hz => mem_image.mpr ⟨_,mem_image_of_mem e (h.1 hz),by simp⟩⟩

omit [Fintype ι] in
theorem Both.increase (h : Both F F' e U P) : Both F F' e U (T ∪ P) :=
  ⟨h.1.trans subset_union_right,h.2.trans (image_mono _ subset_union_right)⟩

theorem paired_avoid (hc : Costs ℓ M C S ε) (hu : Seed ℓ A U)
    (hb : 2*(C+S) ≤ M) (h : Twin F F' e)
    (hf : F.OpenSeason ℓ (ℓ.useful A) C S ε) (hr : F'.OpenSeason ℓ (ℓ.useful A) C S ε)
    (he : Both F F' e U P) (hp : OnCuts P) :
    F.InteriorAvoid ℓ (ℓ.useful A) ε P := by
  induction hn : (univ \ P).card using Nat.strong_induction_on generalizing F F' e P with
  | ind n ih =>
    have bound {D D' : Atlas ι p N M H} {w : Perm (Port p N M)}
        {Q R : Finset (Port p N M)} (ht : Twin D D' w)
        (h₁ : D.OpenSeason ℓ (ℓ.useful A) C S ε) (h₂ : D'.OpenSeason ℓ (ℓ.useful A) C S ε)
        (hm : Both D D' w U Q) (hq : OnCuts Q) (hs : (univ \ Q).card = n)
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
      have hi := ih _ ((card_lt_card hsub).trans_eq hs) ht h₁ h₂ hm.increase hq' rfl
      exact D.machine.avoid (fair _) hd hc.positive (h₁.late_return hc hi hu hR hl hq'
        hm.increase.1 (Disjoint.mono_right hm.1 hd) subset_union_left)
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
      ((bound h.symm hr hf he.flip (h.cuts hp) hq (h.trial (ht.sub hR) hI) hl hD).trans
        (pow_le_pow_of_le_one hε hε' ?_))
    · intro c _ hh v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact fun hl => hh z (hR hz) ((h.live _ _).mp hl)
    rw [card_image_of_injective _ e.injective]
    omega

end Atlas
end Mott

