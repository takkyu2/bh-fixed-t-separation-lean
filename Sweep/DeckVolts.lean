module

public import Sweep.DeckKey

/-! # Stable linear representations of physical contact voltages -/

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

abbrev familyOn (A : Deck B N M l₀) (H V : ℕ) (s : Site L) :=
  Cert.Rep (D.retainsOn A H V s) D.currents (D.linksOn A H V s)

def stationOn (A : Deck B N M l₀) (δ : Site L) (h : Stamp N M) (a : Fin ((κ+1)*p)) (ω : Test B) :=
  (D.repin ω).rowVoltage A.label A.band δ h a

def presentOn (A : Deck B N M l₀) (H V : ℕ) (s : Site L) (h : Stamp N M) (a : Fin ((κ+1)*p)) :=
  ∀ ω, D.retainsOn A H V s ω → (D.repin ω).placed A.label A.band h a

set_option maxHeartbeats 800000 in
theorem row_step_rep (hj : j ∈ D.linksOn A H V s) (hi : B.Input j v)
    (hv : ∀ ω, D.retainsOn A H V s ω → v ∈ (D.repin ω).wire)
    (hn : ∀ ω, (D.repin ω).focus ≠ D.path v) (hs : cushioned 1 δ (B.chart.site (D.path v))) :
    (∀ ω, D.retainsOn A H V s ω → D.path v ∈ (D.repin ω).wire) ∧
      D.familyOn A H V s 1 (D.volts δ v) (D.volts δ (D.path v)) := by
  have hh := hv (D.c,D.root) (D.row_retains_self A H V s)
  rw [repin_self] at hh
  have ht (ω) (hw : D.retainsOn A H V s ω) : D.path v ∈ (D.repin ω).wire :=
    hw (mem_inter.mpr ⟨D.forward hh,D.row_key_output hj hi⟩)
  refine ⟨ht,?_⟩
  have he (ω) (hw : D.retainsOn A H V s ω) := D.volts_step ω (hv _ hw) (ht _ hw) (hn ω) hs
  change v = D.net.left j ∨ v = D.net.right j at hi
  rcases hi with rfl|rfl
  · refine Cert.Rep.at_gate hj fun ω hw => ?_
    rw [he _ hw,Probe.signed_left D.net (B.contacts.built _)]
    rfl
  apply Cert.Rep.symm
  refine Cert.Rep.at_gate hj fun ω hw => ?_
  rw [← neg_sub (D.volts δ (D.net.right j) ω),he _ hw,Probe.signed_right D.net (B.contacts.built _)]
  unfold currents Probe.voltageGap Probe.extend
  rw [neg_ite,neg_neg,neg_zero]
  rfl

omit [NeZero L] in
theorem row_pair_rep (hj : j ∈ D.linksOn A H V s) (hi : B.Input j v) (hi' : B.Input j w)
    (hv : ∀ ω, D.retainsOn A H V s ω → v ∈ (D.repin ω).wire)
    (hw : ∀ ω, D.retainsOn A H V s ω → w ∈ (D.repin ω).wire) (δ : Site L) :
    D.familyOn A H V s 2 (D.volts δ v) (D.volts δ w) := by
  rcases hi with rfl|rfl <;> rcases hi' with rfl|rfl
  · exact Cert.Rep.same ..
  · exact Cert.Rep.two_sides hj fun ω hp => D.both_gap j ω (hv _ hp) (hw _ hp) δ
  · apply Cert.Rep.symm
    exact Cert.Rep.two_sides hj fun ω hp => D.both_gap j ω (hw _ hp) (hv _ hp) δ
  exact Cert.Rep.same ..

theorem row_meet_rep (hj : j ∈ D.linksOn A H V s)
    (ha : D.clearSite A.weeks A.band δ a) (hb : D.clearSite A.weeks A.band δ a')
    (hh : D.presentOn A H V s h a) (hg : D.presentOn A H V s h a')
    (hi : InputOf (D.service A.label) j (h,a)) (hi' : InputOf (D.service A.label) j (h,a')) :
    D.familyOn A H V s 2 (D.stationOn A δ h a) (D.stationOn A δ h a') := by
  have hu ω (hp : D.retainsOn A H V s ω) := (D.repin ω).pre_gate A.order ha (hh _ hp) hi
  have hv ω (hp : D.retainsOn A H V s ω) := (D.repin ω).pre_gate A.order hb (hg _ hp) hi'
  have he := D.row_pair_rep hj (D.at_gate hi ha.tag).2 (D.at_gate hi' hb.tag).2
    (fun ω hp => (hu ω hp).1) (fun ω hp => (hv ω hp).1) δ
  exact he.rewrite fun ω hp => congrArg₂ (· - ·) (hu ω hp).2 (hv ω hp).2

end Mott.Wind.Signal

