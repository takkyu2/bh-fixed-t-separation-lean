module

public import Sweep.IntervalTests
public import Mott.Screening

/-! # Both orientations and all time intervals tested under one physical law -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}

open Chime
variable {τ : Type} {J R k₀ b a j : ℕ} {θ q : ℝ} {P : PM (Chime L)}

open Calendar
variable {T Q V d : ℕ} {s r w h : ℝ} {X : Finset (Site L)}


variable {l₀ : ℕ}


variable {κ : ℕ}
open Cylinder

namespace Timing
variable {K : ℕ} [NeZero K] {ι : Type} {I : Finset ι}
  {W : ι → Finset (Site L)} {D : ℕ} {F : ι → Fin (κ+1)}

theorem stack_bound [NeZero T] (H : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hl : 2*D ≤ l₀+1)
    (G G' : Programme (Fin Q × Fin b) J R b k₀ j) (hk : 2 ≤ K) (hL : 3 ≤ L) (hh : |h| ≤ 3/8)
    (hn : 2048 ≤ n+1) (hn' : m ≤ n)
    (hb : 16 ≤ b) (ht : 12*T^3 ≤ b)
    (hc : Programme.Regime T R k₀ j k a θ)
    (hε : Real.exp (2*q) * Programme.error T J R k₀ j k a θ ≤ 1/4)
    (hsep : Weeks.Split D I W F) (hr : 1 ≤ D) (hs : 0 ≤ q) (hs' : 2*q ≤ D)
    (hw : ∀ i ∈ I, (W i).card ≤ V) (e : ∀ i, ↥(touches (W i)) ↪ Edge T) :
    (particles L K n m).massOn (localRate r w h) univ (fun A =>
      flag (∀ i ∈ I, ¬ E.pass (E.book H.blocks.calendar) (F i) hk hL (W i)
        (fun z => G.passes (e i) k a θ z ∧ G'.passes (e i) k a θ z) A)) ≤
      2 * Real.exp (I.card * (2-q)) * (particles L K n m).partition (localRate r w h) univ := by
  refine H.interval_simultaneous E hl hk hL hh hn hn' hsep hr hs hs' hw _ (fun i hi =>
    G.both_tests G' (H.rate hn) ?_ hb ht hc hε (e i))
  have he := H.frequency (hw i hi) hn
  exact ⟨div_nonneg (H.rate hn)
    (add_nonneg zero_le_one (load_nonneg _ (H.rate hn))),he.1,he.2⟩

end Timing
end Mott

