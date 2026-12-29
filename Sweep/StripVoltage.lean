module

public import Sweep.StageContact

/-! # Voltage at each observed gate, before and after the exchange -/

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


def rowVoltage (α : Stamp N M ≃ τ) (b : Fin (κ+1)) (δ : Site L) (h : Stamp N M)
    (a : Fin ((κ+1)*p)) := D.reading δ (onset B α b h) (Lane.view a).2

variable (ho : StripOrder B E α)
include ho

theorem undisturbed (ht : serial h + 1 = serial k)
    (ha : D.clearSite E b δ a) (hh : D.placed α b h a)
    (hi : ∀ j, ¬InputOf (D.service α) j (h,a)) (he : ((D.service α).run D.c (h,a)).2 = a') :
    D.placed α b k a' ∧ D.rowVoltage α b δ k a' = D.rowVoltage α b δ h a := by
  rw [← D.unmoved hi (serial_bound (show serial h < serial k by omega)) he]
  refine D.short_flight ho (ho.rising b (show serial h < serial k by omega)).le ha
    (E.in_slot (ho.slot b h)).1 (ho.slot b k) hh ?_
  intro u hl hu j hj
  have hu' : u = (B.path j).a := (B.input_iff.mp hj).1
  rw [hu'] at hl hu
  exact hi j (D.gate_of_input hj (ho.catches ht hl hu) ha.tag)

theorem pre_gate (ha : D.clearSite E b δ a) (hh : D.placed α b h a)
    (hi : InputOf (D.service α) j (h,a)) :
    D.active (B.path j).a (Lane.view a).2 ∧
    D.reading δ (B.path j).a (Lane.view a).2 = D.rowVoltage α b δ h a := by
  obtain ⟨hj,hj'⟩ := D.at_gate hi ha.tag
  have h₁ := StripOrder.loc hj
  refine D.short_flight ho (opens_before _ _ h₁.symm rfl) ha (E.in_slot (ho.slot b h)).1
    (by rw [h₁]; exact ho.slot b h) hh ?_
  intro u hl hu
  exact D.only hj' (le_antisymm (h₁.trans_le (layer_le_of_serial hl))
    (layer_le_of_serial hu.le)) (ne_of_gt hu)

theorem at_gap (ha : D.clearSite E b δ a) (hb : D.clearSite E b δ a')
    (hh : D.placed α b h a) (hg : D.placed α b h a')
    (hi : InputOf (D.service α) j (h,a)) (hi' : InputOf (D.service α) j (h,a')) :
    (D.rowVoltage α b δ h a - D.rowVoltage α b δ h a')^2 ≤ 2*D.drop j := by
  obtain ⟨h₁,h₂⟩ := D.pre_gate ho ha hh hi
  obtain ⟨h₃,h₄⟩ := D.pre_gate ho hb hg hi'
  rw [← h₂,← h₄]
  exact D.gap h₁ h₃ (D.at_gate hi ha.tag).2 (D.at_gate hi' hb.tag).2 δ

theorem post_gate (ht : serial h + 1 = serial k)
    (ha : D.clearSite E b δ a) (hb : D.clearSite E b δ a') (hh : D.placed α b h a)
    (hi : InputOf (D.service α) j (h,a)) (he : ((D.service α).run D.c (h,a)).2 = a') :
    D.placed α b k a' ∧ (D.rowVoltage α b δ h a - D.rowVoltage α b δ k a')^2 ≤ D.drop j := by
  obtain ⟨hj,hj'⟩ := D.at_gate hi ha.tag
  obtain ⟨hw,hr⟩ := D.pre_gate ho ha hh hi
  obtain ⟨hf,hi'⟩ := D.flip_at hi (serial_bound (show serial h < serial k by omega)) he
  have hlt := ho.before_next ht hj
  have hn := serial_bound hlt
  have h₁ := D.advances hn hf
  have h₂ := D.off_root hn (Lane.view a').2
  have h₄ : serial (tick n m (B.path j).a) ≤ serial (onset B α b k) := by
    rw [serial_tick hn]; exact hlt
  have h₅ : serial (onset B α b h) ≤ serial (B.path j).a :=
    opens_before _ _ (StripOrder.loc hj).symm rfl
  have h₇ : serial (E.cut (n := n) b) ≤ serial (tick n m (B.path j).a) := by
    rw [serial_tick hn]
    exact ((E.in_slot (ho.slot b h)).1.trans h₅).trans (Nat.le_succ _)
  have h₃ := D.on_strip ho.frame hb (E.between (ho.slot b k) h₇ h₄)
  rw [← h₁] at h₂ h₃
  have hd := D.change hw h₂ h₃ hj'
  have hw' := D.forward hw
  rw [h₁] at hd hw'
  suffices hz : D.placed α b k a' ∧
      D.rowVoltage α b δ k a' = D.reading δ (tick n m (B.path j).a) (Lane.view a').2 by
    exact ⟨hz.1,by rw [← hr,hz.2]; exact hd⟩
  refine D.short_flight ho h₄ hb h₇ (ho.slot b k) hw' ?_
  intro u hl hu j' hv
  rw [serial_tick hn] at hl
  have ht' : u = (B.path j').a := (B.input_iff.mp hv).1
  have h₆ := ho.catches (j := j') ht (by rw [← ht']; omega) (ht' ▸ hu)
  exact D.only hi' (by rw [ht',StripOrder.loc hj,StripOrder.loc h₆]) (by omega) j' hv

end Mott.Wind.Signal

