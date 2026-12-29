module

public import Sweep.Waypoints

/-! # Passing both rows between overlapping spatial charts -/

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

variable {F' : Atlas ι p N M H} {A' : Point → Prop} {φ : Point → Point}


variable {i₀ : Fin (M+1)}

def Transfer (B : ℕ) (ε η : ℝ) :=
  ∃ ρ ∈ Set.Icc (0:ℝ) 1, ε ≤ ρ^4 ∧ (2*((B:ℝ)+1))*ρ ≤ 2*η*(1/8)

theorem promised.mono (h : promised F ℓ A ε i₀ z D₀ δ) (hd : δ ≤ ρ) :
    promised F ℓ A ε i₀ z D₀ ρ :=
  fun _ _ _ hu => (h _ _ _ hu).trans hd

theorem Connect.hand {ε' : ℝ} (h : Connect F F' ℓ A V f φ)
    (hd : Depot ℓ A' m η V f) (d₀ : Quota ℓ M t k m ε' ζ η)
    (hs : Matched F ℓ A C S ε i₀) (hc : Costs ℓ M C S ε)
    (hi : Transfer ℓ.B ε η) (z : Port p N M) :
    promised F ℓ A ε i₀ z (stockedEnds F' ℓ.B i₀ z V f η) ((1/8:ℝ)^ℓ.capacity) := by
  intro U W g hu
  have hp := hs.avoid hc hu
  have he := d₀.rate
  refine le_trans ?_ (few_faults (P := (fair ι).law)
    (G := missing F' ℓ.B i₀ z f) (E := belongs F z (bothPosts F ℓ.B U g i₀)) ℓ.capacity
    (by positivity) (by linarith only [he,d₀.power_small]) hd.many ?_)
  · apply Weighted.event_mono
    rintro c _ ⟨hn,h'⟩
    rw [show (2:ℝ)*(2*η) = 4*η by ring]
    exact ⟨h',(not_le.mp hn).le⟩
  intro Q hq hsize
  have hh := hc.positive
  obtain ⟨ρ,hρ,hr,hi⟩ := hi
  have := hρ.1
  exact (h.way_missed hq hsize hs hc hρ hr hp z).trans (pow_le_pow_left₀ (by positivity) hi _)

def covering (F : ℕ → Atlas ι p N M H) (ℓ : Layout H) (A : ℕ → Point → Prop)
    (z : Port p N M) (j : ℕ) (c : Toss ι) :=
  ∀ a ≤ j, sheltered (F a) ℓ (A a) z c

variable {Fs : ℕ → Atlas ι p N M H} {As : ℕ → Point → Prop} {j : ℕ}
  {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}

structure RowChain (Fs : ℕ → Atlas ι p N M H) (ℓ : Layout H) (As : ℕ → Point → Prop)
    (j C S t m : ℕ) (rates loss : ℕ → ℝ) (copies : ℕ → ℕ) (ζ : ℝ) (i₀ : Fin (M+1)) : Prop where
  season : ∀ a ≤ j, Matched (Fs a) ℓ (As a) C S (rates a) i₀
  costs : ∀ a ≤ j, Costs ℓ M C S (rates a)
  fine : ∀ a ≤ j, FineRate ℓ.b (rates a)
  quota : ∀ a ≤ j, Quota ℓ M t (copies a) m (rates a) ζ (loss a)
  pay : ∀ a < j, Transfer ℓ.B (rates a) (loss (a+1))
  connect : ∀ a < j, ∃ V f φ,
    Connect (Fs a) (Fs (a+1)) ℓ (As a) V f φ ∧ Depot ℓ (As (a+1)) m (loss (a+1)) V f

def onwards (Fs : ℕ → Atlas ι p N M H) (ℓ : Layout H) (As : ℕ → Point → Prop)
    (z : Port p N M) (a j : ℕ) (c : Toss ι) :=
  ∀ b, a ≤ b → b ≤ j → sheltered (Fs b) ℓ (As b) z c

theorem RowChain.relay (h : Climb ℓ g u Z₀ L) (d₀ : RowChain Fs ℓ As j C S t m rates loss copies ζ i₀)
    (z : Port p N M) {a : ℕ} (ha : a ≤ j) :
    ∃ D₀ : Toss ι → Prop, promised (Fs a) ℓ (As a) (rates a) i₀ z D₀ ((1/4:ℝ)^ℓ.capacity) ∧
      (fair ι).law.event (fun c => D₀ c ∧ ¬onwards Fs ℓ As z a j c) ≤
        ((j-a:ℕ):ℝ)*(1/2)^ℓ.capacity := by
  induction ha using Nat.decreasingInduction with
  | self =>
    refine ⟨sheltered (Fs j) ℓ (As j) z,(root_sheltered h (d₀.fine j le_rfl)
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
    have h₁ := root_sheltered h (d₀.fine a ha.le) hs hp z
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

