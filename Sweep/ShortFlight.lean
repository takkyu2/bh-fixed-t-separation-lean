module

public import Sweep.StripOrder

/-! # Transport of a voltage between physical contacts inside one strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind.Signal
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M κ l₀ : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
  {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book (Fin (κ+1) × τ) L K n m p d} {j : B.Mark} {b : Fin (κ+1)}
  {v v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

variable (D : Signal B)


def tagAt (E : Weeks κ l₀ m) (b : Fin (κ+1)) (s : Site L) :=
  Lane.join b (B.localName E D.π b s)

def clearSite (E : Weeks κ l₀ m) (b : Fin (κ+1)) (δ : Site L) (a : Fin ((κ+1)*p)) :=
  ∃ s, B.BlockSite E b s ∧ cushioned 2 δ s ∧ a = D.tagAt E b s

omit [Fintype τ] [DecidableEq τ] [NeZero L] in
theorem clearSite.tag {D : Signal B} (h : D.clearSite E b δ a) :
    (Lane.view a).1 = b := by
  obtain ⟨s,_,_,rfl⟩ := h
  simp only [tagAt,Lane.view_join]

omit [Fintype τ] [DecidableEq τ] [NeZero L] in
theorem near_start (hf : B.Framed E) (hs : B.BlockSite E b s) (hl : E.slot b l.1) :
    separation s (B.chart.site (markPort D.π l (B.localName E D.π b s))) ≤ 1 := by
  have ht := B.holds E hf D.aligned hs hl
  by_cases hf : B.Free l s
  · rw [ht.1 hf,sep_self]; omega
  unfold Book.Free at hf
  push Not at hf
  obtain ⟨j,hj,hb⟩ := hf
  have he := ht.2 j hj hb
  let z := markPort D.π (B.path j).a (B.localName E D.π b s)
  have hi : B.Input j z := B.input_iff.mpr ⟨rfl,he.symm ▸ hj⟩
  have hh := B.between D.aligned.follows hi hb
  unfold z at hh
  rw [carry_mark] at hh
  have hv := B.follows_edge z
  rw [B.launch_dest j (B.input_iff.mp hi).1 (B.input_iff.mp hi).2,
    show B.chart.site z = s from he,← hh] at hv
  simpa only [sep_self,zero_add] using (cubic_sep s hv).2


omit [Fintype τ] [DecidableEq τ] [NeZero L] in
theorem near_exit (hf : B.Framed E) (hs : B.BlockSite E b s) (hl : E.slot b l.1) :
    separation s (B.chart.dest (markPort D.π l (B.localName E D.π b s))) ≤ 2 := by
  let z := markPort D.π l (B.localName E D.π b s)
  have he : separation (B.chart.site z) (B.chart.dest z) ≤ 1 := by
    simpa only [sep_self,zero_add] using (cubic_sep (B.chart.site z) (B.follows_edge z)).2
  exact (sep_triangle _ (B.chart.site z) _).trans (Nat.add_le_add (D.near_start hf hs hl) he)

omit [Fintype τ] [DecidableEq τ] in
theorem on_strip (hf : B.Framed E) (ha : D.clearSite E b δ a) (hl : E.slot b l.1) :
    cushioned 1 δ (B.chart.site (markPort D.π l (Lane.view a).2)) := by
  obtain ⟨s,hs,ht,rfl⟩ := ha
  rw [tagAt,Lane.view_join]
  exact ht.move (D.near_start hf hs hl)

theorem short_flight (ho : StripOrder B E α) (ht : serial l ≤ serial l') (ha : D.clearSite E b δ a)
    (h₁ : serial (E.cut (n := n) b) ≤ serial l) (h₂ : E.slot b l'.1)
    (hh : D.active l (Lane.view a).2)
    (hf : ∀ u, serial l ≤ serial u → serial u < serial l' → ∀ j,
      ¬B.Input j (markPort D.π u (Lane.view a).2)) :
    D.active l' (Lane.view a).2 ∧ D.reading δ l' (Lane.view a).2 = D.reading δ l (Lane.view a).2 := by
  refine interval_induction (A := fun u => D.active u (Lane.view a).2 ∧ D.reading δ u (Lane.view a).2 = D.reading δ l (Lane.view a).2)
    ht ⟨hh,rfl⟩ ?_
  intro u hl hu ih
  have hi := hf u hl hu
  have ht' := serial_bound hu
  have hflip := B.contacts.flip_other D.c (markPort D.π u (Lane.view a).2)
    (fun j h => hi j (.inl h)) (fun j h => hi j (.inr h))
  have he := D.advances ht' hflip
  have hn := D.off_root ht' (Lane.view a).2
  have hh' : E.slot b (tick n m u).1 :=
    E.between (t := l') h₂ (by rw [serial_tick ht']; omega) (by rw [serial_tick ht']; omega)
  have hs := D.on_strip ho.frame ha hh'
  rw [← he] at hn hs
  exact ⟨by rw [active,← he]; exact D.forward ih.1,
    (show D.reading δ (tick n m u) (Lane.view a).2 = D.reading δ u (Lane.view a).2 by
      rw [reading,← he,D.stay ih.1 hn hs hi]; rfl).trans ih.2⟩


end Mott.Wind.Signal

