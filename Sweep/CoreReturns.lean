module

public import Sweep.CoreTrial

/-! # First-return estimates on the first interior row by reversing the circuit -/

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

variable {ℓ : Layout H} [Fintype ι] [NeZero L] [NeZero p]
  {ε : ℝ} {C : ℕ} {u : Occ (Site L) p} {σ : Toss ι → Wiring p} {s : Site L}

variable {t l : ℕ}


variable {j : ℕ} {F' : Atlas ι p N M H} {e : Perm (Port p N M)}

omit [Fintype ι] [NeZero p] in
theorem Twin.returns (h : Twin F F' e) (ht : T ⊆ P) (c : Toss ι) :
    (Mott.returns (F.machine.run c) P T : ℝ) =
      Mott.returns (F'.machine.run c) (P.image e) (T.image e) := by
  apply returns_turn ht
  intro z
  rw [h.inverse]
  simp

namespace Strip
variable (h : F.Strip ℓ A u σ C S ε)
include h

theorem sample_return_one (he : Twin F F' e) (hg : F'.OpenSeason ℓ (ℓ.useful A) C S ε)
    (hp : Both F F' e (reservoir ℓ A) P) (hc : OnCuts P)
    (hd : ℓ.Density l j) (hi : i.val = 1) (w : ℓ.Index l × Site (ℓ.sideAt j)) :
    let T := ℓ.innerDraw A u N i l j w
    (fair ι).law.eval (fun c => (returns (F.machine.run c) (T ∪ P) T : ℝ)) ≤
      Fintype.card (ℓ.Offset l j)*ε^4 := by
  intro T
  have hk : T.card ≤ Fintype.card (ℓ.Offset l j) := Samplers.draw_size _ _ _ _
  rcases eq_empty_or_nonempty T with ht|ht
  · simp only [ht,returns,filter_empty,card_empty,Nat.cast_zero,Weighted.eval_const,zero_mul]
    positivity
  obtain ⟨z,hz⟩ := ht
  have ho : ℓ.occupied A := ⟨_,(h.picked hz).2.1⟩
  have hti := h.trial hd i w
  have hn : InStrip T := by
    intro v hv hi'
    have : v.1.1.val = 1 := by rw [(h.picked hv).2.2.1,hi]
    rw [hi',Fin.val_zero] at this; omega
  have hlate := he.late hti hn h.slack (fun v hv => by
    rw [(h.picked hv).2.2.1,hi]; have := h.costs.duration; omega)
  have he' : Disjoint (T.image e) (F'.smallPins ℓ A) := by
    refine disjoint_left.mpr ?_
    intro v hv hp'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    have hx := pinned_owner hg.sound hp'
    rw [(he.marked (hti.listed q hq) (hn q hq)).2.1] at hx
    exact (h.picked hq).2.2.2 hx
  have hp' := hp.increase (T := T)
  have hc' := he.cuts (union_cuts hti.oncuts hc)
  have ha := paired_avoid h.costs ho.seed h.slack he.symm hg h.season hp'.flip hc'
  have hu : T.image e ⊆ (T ∪ P).image e := image_mono _ subset_union_left
  have hh := hg.late_return h.costs ha ho.seed (he.trial hti hn) hlate hc' hp'.2 he' hu
  have hx := fun c => he.returns (T := T) (P := T ∪ P) subset_union_left c
  simp only [hx,returns_eq,Weighted.eval_sum]
  simp only [Weighted.event_flag,card_image_of_injective _ e.injective] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))

theorem draw_pins (hd : ℓ.Density l j) (hi : i.val = 1) :
    ∃ P : Finset (Port p N M), P.card ≤ 2*((M+1)*H^3*ℓ.capacity) ∧
      ∀ w, let T := ℓ.innerDraw A u N i l j w
        (fair ι).law.eval (fun c => (returns (F.machine.run c) (T ∪ P) T : ℝ)) ≤
          Fintype.card (ℓ.Offset l j)*ε^4 := by
  obtain ⟨G,e,he,hg⟩ := h.dual
  let P := F.smallPins ℓ A ∪ (G.smallPins ℓ A).image e.symm
  have hp : OnCuts P := union_cuts cutoff (he.symm.cuts cutoff)
  refine ⟨P,?_,h.sample_return_one he hg ?_ hp hd hi⟩
  · unfold P
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (F.small_size _ _)
      (card_image_le.trans (G.small_size _ _)))
  refine ⟨subset_union_left,fun z hz => ?_⟩
  exact mem_image.mpr ⟨_,mem_union_right _ (mem_image_of_mem (e.symm) hz),by simp⟩

end Strip
end Atlas
end Mott

