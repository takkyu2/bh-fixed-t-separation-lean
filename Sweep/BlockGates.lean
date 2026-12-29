module

public import Sweep.BlockObserve

/-! # The physically installed gates obey the interior time evolution -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero T] {F : Frame T L} {x : τ → Chime T}
  {t : Stamp N M} {u : Site T}


variable [NeZero p] (hc : B.Framed h)

def badge (π : Reel p n m) (b : Fin (k+1)) (F : Frame T L) (u : Site T) :=
  Lane.join b (B.localName h π b (F.loc u))

include hc

theorem block_left_iff (ha : B.Aligned π) (H : B.BlockShows h b F x) (hu : Interior u 1) :
    (Lane.level (B.panel ha.follows) α).left i = (t,B.badge h π b F u) ↔
      B.trial i = (b,α t) ∧ (B.path i).x = F.loc u := by
  change (α.symm (B.trial i).2,Lane.join (B.group i) (B.source π i)) =
    (t,Lane.join b (B.localName h π b (F.loc u))) ↔ ((B.group i,(B.trial i).2) = _ ∧ _)
  rw [Prod.mk.injEq,α.symm_apply_eq,Lane.eq_join,Prod.mk.injEq]
  by_cases hh : B.group i = b
  · rw [B.local_source_iff h hc ha hh (H.1 _ (F.at_window hu))]
    tauto
  tauto

theorem block_right_iff (ha : B.Aligned π) (H : B.BlockShows h b F x) (hu : Interior u 1) :
    (Lane.level (B.panel ha.follows) α).right i = (t,B.badge h π b F u) ↔
      B.trial i = (b,α t) ∧ (B.path i).y = F.loc u := by
  change (α.symm (B.trial i).2,Lane.join (B.group i) (B.sink π i)) =
    (t,Lane.join b (B.localName h π b (F.loc u))) ↔ ((B.group i,(B.trial i).2) = _ ∧ _)
  rw [Prod.mk.injEq,α.symm_apply_eq,Lane.eq_join,Prod.mk.injEq]
  by_cases hh : B.group i = b
  · rw [B.local_sink_iff h hc ha hh (H.1 _ (F.at_window hu))]
    tauto
  tauto

variable [DecidableEq τ] (ξ : Wiring ((k+1)*p))

include ξ
theorem block_gate_iff (ha : B.Aligned π) (H : B.BlockShows h b F x) (hu : Interior u 1) :
    InputOf ((Lane.level (B.panel ha.follows) α).machine ξ) i (t,B.badge h π b F u) ↔
      meets (x (α t)) u ∧ (B.observe α b F).get t = some i := by
  let A := Lane.level (B.panel ha.follows) α
  change A.left i = (t,B.badge h π b F u) ∨ A.right i = (t,B.badge h π b F u) ↔ _
  rw [B.block_left_iff h α hc ha H hu,B.block_right_iff h α hc ha H hu,← and_or_left]
  constructor
  · rintro ⟨ht,hh⟩
    have hw : B.watches F i := mem_touches.mpr
      (by rcases hh with h|h
          · exact .inl (show (B.path i).x ∈ F.window by rw [h]; exact F.at_window hu)
          exact .inr (show (B.path i).y ∈ F.window by rw [h]; exact F.at_window hu))
    have hr := (B.block_reads_iff h α H).mpr ⟨hw,ht⟩
    exact ⟨(B.block_read_meets h α H hr).mpr hh,hr⟩
  rintro ⟨hm,hr⟩
  exact ⟨((B.block_reads_iff h α H).mp hr).2,(B.block_read_meets h α H hr).mp hm⟩

theorem block_flip_rule (ha : B.Aligned π) (H : B.BlockShows h b F x) (hu : Interior u 2)
    (c : Toss B.Mark) {v : Bool} (hv : (B.observe α b F).Reads t c v) :
    (Lane.level (B.panel ha.follows) α).flip c (t,B.badge h π b F u) =
      (t,B.badge h π b F (act (x (α t)) v u)) := by
  have hu' := hu.mono (show 1 ≤ 2 by decide)
  by_cases hm : meets (x (α t)) u
  · obtain ⟨i,hi⟩ := B.block_read_hit h α H hu' hm
    have ht := ((B.block_reads_iff h α H).mp hi).2
    obtain ⟨e,he,h₁,h₂⟩ := B.block_read_edge h α H hi
    rw [he,meets] at hm
    have hn : Interior (act (some e) true u) 1 := hu.shift (by
      have hh := moved (some e) true u
      simp only [Chime.toll] at hh
      split at hh <;> omega)
    rw [he]
    rcases hm with h'|h'
    · subst u
      simp only [act,ite_true,exchange,swap_apply_left] at hn
      have hl := (B.block_left_iff h α hc ha H hu').mpr ⟨ht,h₁.symm⟩
      have hr := (B.block_right_iff h α hc ha H hn).mpr ⟨ht,h₂.symm⟩
      rw [← hl,Pairs.flip_left,hl,hr,hv i hi]
      cases v <;> simp [act,exchange]
    subst u
    simp only [act,ite_true,exchange,swap_apply_right] at hn
    have hl := (B.block_left_iff h α hc ha H hn).mpr ⟨ht,h₁.symm⟩
    have hr := (B.block_right_iff h α hc ha H hu').mpr ⟨ht,h₂.symm⟩
    rw [← hr,Pairs.flip_right,hl,hr,hv i hi]
    cases v <;> simp [act,exchange]
  rw [Chime.stay hm]
  have hn (i : B.Mark) : ¬InputOf ((Lane.level (B.panel ha.follows) α).machine ξ) i (t,B.badge h π b F u) :=
    fun hv' => hm ((B.block_gate_iff h α hc ξ ha H hu').mp hv').1
  exact Pairs.flip_other _ _ _ (fun i hi => hn i (.inl hi.symm))
    (fun i hi => hn i (.inr hi.symm))

theorem block_view (ha : B.Aligned π) (H : B.BlockShows h b F x) :
    OpenView ((Lane.level (B.panel ha.follows) α).machine ξ) (B.badge h π b F) (x ∘ α) (B.observe α b F) := by
  refine ⟨?_,fun _ _ hu _ => B.block_gate_iff h α hc ξ ha H (hu.mono (by decide)),
    fun _ _ hu => B.block_read_hit h α H (hu.mono (by decide)),?_⟩
  · intro u v hu hv he
    exact F.injective (B.local_injective h hc (H.1 _ (F.at_window hu)) (H.1 _ (F.at_window hv)) (Lane.eq_join.mp he).2)
  intro t u hu c v hv ht
  change dial (seamOnly N M ξ) ((Lane.level (B.panel ha.follows) α).flip c _) = _
  rw [B.block_flip_rule h α hc ξ ha H hu c hv]
  change (tick N M t,seamOnly N M ξ t.1 t.2 _) = _
  rw [seamOnly,ite_eq_right ht,Perm.one_apply]
  rfl


end Book
end Mott
