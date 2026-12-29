module

public import Sweep.StripPanel

/-! # The two absorbing sets and returning an interior participant to the physical cut -/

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


def LightPins (ℓ : Layout H) (M : ℕ) {N p : ℕ} (P : Finset (Port p N M)) :=
  OnCuts P ∧ P.card ≤ 2*((M+1)*H^3*(ℓ.b^ℓ.n)^3)

omit [Fintype ι] [NeZero L] [NeZero p] in
theorem rows_light (F : Atlas ι p N M H) (hp : OnCuts P)
    (t : ℕ) (c : Toss ι) {v : Port p N M} (hv : v.1.2 = 0)
    (hs : v ∈ shadow (F.machine.run c) (t*((M+1)*(N+1))) P) :
    v ∈ shadow (F.machine.run c ^ (N+1)) (t*(M+1)) P := by
  obtain ⟨j,hj',hw⟩ := shadow_contact hs
  have h₁ := F.landing_step c hv j
  rw [show ((F.machine.run c ^ j) v).1.2 = 0 from hp _ hw] at h₁
  have hd : (N+1) ∣ j := by
    have hx := congrArg Fin.val h₁.symm
    rw [Fin.val_zero,Fin.val_natCast] at hx
    exact Nat.dvd_of_mod_eq_zero hx
  obtain ⟨k,rfl⟩ := hd
  have hk : k ≤ t*(M+1) := by
    rw [← Nat.mul_assoc] at hj'
    exact Nat.le_of_mul_le_mul_left (hj'.trans_eq (Nat.mul_comm _ _)) (by omega)
  rw [pow_mul] at hw
  exact shadow_later hk hw

namespace Strip
variable (h : F.Strip ℓ A u σ C S ε)
include h

theorem many_rows : 2 ≤ M := by
  have := h.slack; have := h.costs.duration; omega

theorem pins : ∃ P : Finset (Port p N M), LightPins ℓ M P ∧
    (ℓ.occupied A → F.InteriorAvoid ℓ (ℓ.useful A) ε P) := by
  obtain ⟨G,e,he,hg⟩ := h.dual
  let P := F.smallPins ℓ A ∪ (G.smallPins ℓ A).image e.symm
  have hp : OnCuts P := union_cuts cutoff (he.symm.cuts cutoff)
  refine ⟨P,⟨hp,?_⟩,fun ho => paired_avoid h.costs ho.seed h.slack he h.season hg ?_ hp⟩
  · unfold P
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_le_card (F.pins_sub _ _)).trans (F.large_size _ _))
      (card_image_le.trans ((card_le_card (G.pins_sub _ _)).trans (G.large_size _ _))))
  refine ⟨subset_union_left,fun z hz => ?_⟩
  exact mem_image.mpr ⟨_,mem_union_right _ (mem_image_of_mem (e.symm) hz),by simp⟩

omit h [Fintype ι] [NeZero p] [NeZero L] in
theorem shadow_bound (hp : LightPins ℓ M P) (t : ℕ) (c : Toss ι) :
    (shadow (F.machine.run c ^ (N+1)) (t*(M+1)) P).card ≤ 2*rush ℓ N M t := by
  refine (shadow_size _ _ _).trans ((Nat.mul_le_mul_left _ hp.2).trans_eq ?_)
  rw [rush,mul_left_comm]

theorem interior (hx : ℓ.useful A (parent H x)) (hd : Deep H ℓ.B (parent H x) x)
    (i : Fin (M+1)) (hi : i.val = 1) (c : Toss ι) :
    ∃ y, parent H y = parent H x ∧
      back (F.machine.run c) (F.mark i x) (N+1) = F.mark 0 y := by
  have hs := h.season.sound _ hx
  obtain ⟨u,hu,he⟩ := venue_at hd.mem hs.pad
  have hh : 1*ℓ.B+3 ≤ H := by have := ℓ.gap; have := ℓ.speed; omega
  obtain ⟨v,hv,hh'⟩ := hs.view.locate (W := 1) (by exact hi.ge) hs.speed (hu.mono hh)
    (back (F.machine.run c) (F.mark i x))
    (by rw [back_zero,mark,seats,Function.comp_apply,he])
    (fun _ => ⟨c,apply_back _ _ _⟩) (n := N+1) (by omega)
  have hn := Interior_near (X := parent H x) hu hh' (by omega)
  rw [he,one_mul] at hn
  refine ⟨venue H (parent H x) v,(hd.shift hn (d := 0) (by omega)).owner,?_⟩
  rw [hv,mark]
  have hi' : i = finRotate _ 0 := by
    have h₁ := h.many_rows
    apply Fin.ext
    have hr : (0:Fin (M+1)).val < M := by simp; omega
    rw [hi,finRotate_of_lt hr]; rfl
  rw [hi',cut,rewind_edge]; rfl

theorem live_bound (hp : ℓ.occupied A → F.InteriorAvoid ℓ (ℓ.useful A) ε P)
    (hx : ℓ.useful A (parent H x)) (hi : i ≠ 0) :
    (fair ι).law.event (fun c => ¬Live (F.machine.run c) P (F.mark i x)) ≤ ε := by
  obtain ⟨_,hl,he⟩ := (h.season.sound _ hx).label ((mem_tiles ℓ.width).mpr rfl) i
  have ht := single_trial h.costs.spatial hl (show ℓ.useful A (F.box (F.mark i x)) by rwa [he])
  have hb : InStrip {F.mark i x} := by
    intro z hz; rw [mem_singleton.mp hz]; exact hi
  simpa using (hp ⟨_,hx⟩).event h.costs.positive.le ht hb

end Strip
end Atlas
end Mott

