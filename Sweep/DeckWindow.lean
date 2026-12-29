module

public import Sweep.DeckVolts

/-! # Transport past a gate while changing the marked closed cycle -/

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
  {v w v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

variable (D : Signal B)

variable {T V k₀ a₀ : ℕ} {f : Site T → Fin ((κ+1)*p)} {u q : Site T} {word : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)} {ρ : ℝ}

variable {A : Deck B N M l₀}

theorem row_pass_rep (ht : serial h + 1 = serial k)
    (ha : D.clearSite A.weeks A.band δ a) (hb : D.clearSite A.weeks A.band δ a') (hh : D.presentOn A H V s h a)
    (hjmem : j ∈ D.linksOn A H V s) (hi : InputOf (D.service A.label) j (h,a))
    (he : ((D.service A.label).run D.c (h,a)).2 = a') :
    D.presentOn A H V s k a' ∧ D.familyOn A H V s 1 (D.stationOn A δ h a) (D.stationOn A δ k a') := by
  obtain ⟨hj,hj'⟩ := D.at_gate hi ha.tag
  have hh' ω (hw : D.retainsOn A H V s ω) := (D.repin ω).pre_gate A.order ha (hh _ hw) hi
  obtain ⟨hf,hi'⟩ := D.flip_at hi (serial_bound (show serial h < serial k by omega)) he
  have hlt := A.order.before_next ht hj
  have hn := serial_bound hlt
  have h₁ := D.advances hn hf
  have h₂ (ω) := (D.repin ω).off_root hn (Lane.view a').2
  have h₄ : serial (tick n m (B.path j).a) ≤ serial (onset B A.label A.band k) := by
    rw [serial_tick hn]; exact hlt
  have h₅ : serial (onset B A.label A.band h) ≤ serial (B.path j).a :=
    opens_before _ _ (StripOrder.loc hj).symm rfl
  have h₇ : serial (A.weeks.cut (n := n) A.band) ≤ serial (tick n m (B.path j).a) := by
    rw [serial_tick hn]
    exact ((A.weeks.in_slot (A.order.slot A.band h)).1.trans h₅).trans (Nat.le_succ _)
  have h₃ := D.on_strip A.order.frame hb (A.weeks.between (A.order.slot A.band k) h₇ h₄)
  rw [← h₁] at h₃
  obtain ⟨hp,hr⟩ := D.row_step_rep hjmem hj' (fun ω hw => (hh' ω hw).1)
    (fun ω => by rw [h₁]; exact h₂ ω) h₃
  rw [h₁] at hp hr
  have hz (ω) (hw : D.retainsOn A H V s ω) :
      (D.repin ω).placed A.label A.band k a' ∧
      (D.repin ω).rowVoltage A.label A.band δ k a' =
        (D.repin ω).reading δ (tick n m (B.path j).a) (Lane.view a').2 := by
    refine (D.repin ω).short_flight A.order h₄ hb h₇ (A.order.slot _ _) (hp ω hw) ?_
    intro u hl hu j' hv
    rw [serial_tick hn] at hl
    have ht' : u = (B.path j').a := (B.input_iff.mp hv).1
    have h₆ := A.order.catches (j := j') ht (by rw [← ht']; omega) (ht' ▸ hu)
    exact D.only hi' (by rw [ht',StripOrder.loc hj,StripOrder.loc h₆]) (by omega) j' hv
  exact ⟨fun ω hw => (hz _ hw).1,hr.rewrite fun ω hw =>
    congrArg₂ (· - ·) (hh' ω hw).2 (hz ω hw).2.symm⟩

theorem row_skip_rep (ht : serial h + 1 = serial k)
    (ha : D.clearSite A.weeks A.band δ a) (hh : D.presentOn A H V s h a)
    (hi : ∀ j, ¬InputOf (D.service A.label) j (h,a)) (he : ((D.service A.label).run D.c (h,a)).2 = a') :
    D.presentOn A H V s k a' ∧ D.familyOn A H V s 0 (D.stationOn A δ h a) (D.stationOn A δ k a') := by
  have hn := serial_bound (show serial h < serial k by omega)
  have hz (ω) (hw : D.retainsOn A H V s ω) :=
    (D.repin ω).undisturbed A.order ht ha (hh ω hw) hi
      (((D.repin ω).unmoved hi hn rfl).symm.trans (D.unmoved hi hn he))
  exact ⟨fun ω hw => (hz _ hw).1,0,Cert.Box.zero _ _,fun ω hw => by
    simp only [stationOn,(hz ω hw).2,sub_self,Pi.zero_apply,zero_mul,sum_const_zero]⟩

end Mott.Wind.Signal

