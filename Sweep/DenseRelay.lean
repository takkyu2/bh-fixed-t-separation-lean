module

public import Sweep.ReadBox
public import Winding.PlotRelay

/-! # Propagate a density test inside a time strip -/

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



variable {i₀ : Fin (M+1)} {l j : ℕ} {Q : Toss ι → Point → ℝ}
  {centres : Site t → Point → Point}


open Plots

def denseInside (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (z : Port p N M) (c : Toss ι) :=
  Tame ℓ (F.strip_fitTest ℓ (ℓ.useful A) {z} c)

theorem dense_root (h : Climb ℓ g u Z₀ L) (e : FineRate ℓ.b ε)
    (hs : Matched F ℓ A C S ε i₀) (hc : Costs ℓ M C S ε) (z : Port p N M) :
    promised F ℓ A ε i₀ z (denseInside F ℓ A z) ((1/8:ℝ)^ℓ.capacity) := by
  intro U V f hu
  have hp := hs.avoid hc hu
  have he : (1:ℝ) ≤ 2*(L:ℝ)^3 := by
    have hi := one_le_pow₀ h.origin (n := 3)
    linarith
  refine le_trans ?_ (tame_rate h e he (hs.forward.rare hc hp))
  apply Weighted.event_mono
  rintro c _ ⟨hn,hp⟩
  exact fun hh => hn (Tame.mono hh (fun _ h' => hp.protect h'))

def allDense (F : ℕ → Atlas ι p N M H) (ℓ : Layout H) (A : ℕ → Point → Prop)
    (z : Port p N M) (j : ℕ) (c : Toss ι) :=
  ∀ a ≤ j, denseInside (F a) ℓ (A a) z c

variable {Fs : ℕ → Atlas ι p N M H} {As : ℕ → Point → Prop} {j : ℕ}
  {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}

def nextDense (Fs : ℕ → Atlas ι p N M H) (ℓ : Layout H) (As : ℕ → Point → Prop)
    (z : Port p N M) (a j : ℕ) (c : Toss ι) :=
  ∀ b, a ≤ b → b ≤ j → denseInside (Fs b) ℓ (As b) z c

theorem RowChain.sendDense (h : Climb ℓ g u Z₀ L) (d₀ : RowChain Fs ℓ As j C S t m rates loss copies ζ i₀)
    (z : Port p N M) {a : ℕ} (ha : a ≤ j) :
    ∃ D₀ : Toss ι → Prop, promised (Fs a) ℓ (As a) (rates a) i₀ z D₀ ((1/4:ℝ)^ℓ.capacity) ∧
      (fair ι).law.event (fun c => D₀ c ∧ ¬nextDense Fs ℓ As z a j c) ≤
        ((j-a:ℕ):ℝ)*(1/2)^ℓ.capacity := by
  induction ha using Nat.decreasingInduction with
  | self =>
    refine ⟨denseInside (Fs j) ℓ (As j) z,(dense_root h (d₀.fine j le_rfl)
      (d₀.season j le_rfl) (d₀.costs j le_rfl) z).mono
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _),?_⟩
    rw [event_none (fun c he => he.2 (fun b hb hb' => by rw [show b = j by omega]; exact he.1))]
    positivity
  | of_succ a ha ih =>
    obtain ⟨D,hD,hE⟩ := ih
    obtain ⟨V,f,φ,hc,hd⟩ := d₀.connect a ha
    have hs := d₀.season a ha.le
    have hp := d₀.costs a ha.le
    have ht := d₀.quota (a+1) ha
    have h₁ := dense_root h (d₀.fine a ha.le) hs hp z
    have h₂ := hc.hand hd ht hs hp (d₀.pay a ha) z
    refine ⟨_,(h₁.both h₂).mono (trip_rate ℓ),?_⟩
    refine le_trans ?_ ((((fair ι).law.event_or _ _).trans
      (add_le_add (hd.release_ends ht hD) hE)).trans_eq ?_)
    · apply Weighted.event_mono
      rintro c _ ⟨⟨hs',ht'⟩,hl⟩
      by_cases hn : D c
      · right
        refine ⟨hn,fun h' => hl ?_⟩
        intro b hab hbj
        rcases eq_or_lt_of_le hab with rfl|hh
        · exact hs'
        exact h' b hh hbj
      exact Or.inl ⟨hn,ht'⟩
    rw [show j-a = (j-(a+1))+1 by omega,Nat.cast_add,Nat.cast_one]
    ring

end Mott.Wind

