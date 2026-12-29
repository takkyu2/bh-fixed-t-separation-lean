module

public import Sweep.PrefixTests
public import Mott.Screening

/-! # Both orientations tested under a single clock lottery -/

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

namespace Programme
variable (G G' : Programme τ J R b k₀ j)

theorem both_tests [Fintype τ] [DecidableEq τ] [NeZero T] {v : ℝ}
    (hv : 0 ≤ v) (hp : Pace b (Timing.chance X v))
    (hb : 16 ≤ b) (ht : 12*T^3 ≤ b)
    (hc : Regime T R k₀ j k a θ)
    (hε : Real.exp (2*q) * error T J R k₀ j k a θ ≤ 1/4)
    (e : ↥(touches X) ↪ Edge T) : TrialBound hv q (fun z => G.passes e k a θ z ∧ G'.passes e k a θ z) := by
  obtain ⟨P,hP⟩ := full_exists hp ht
  unfold TrialBound
  rw [← lottery_select e hv P hP,Weighted.event_flag,PM.rows_observe]
  have he := add_le_add hε hε
  rw [← mul_add] at he
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (he.trans (by norm_num))
  refine (Weighted.event_mono _ ?_).trans ((Weighted.event_or _ _ _).trans
    (add_le_add (G.test_bound hp hP hb hc) (G'.test_bound hp hP hb hc)))
  intro x _ hn
  by_contra! hh
  exact hn ⟨⟨x,hh.1,fun _ => rfl⟩,⟨x,hh.2,fun _ => rfl⟩⟩

end Programme

namespace Timing
variable {K : ℕ} [NeZero K] {ι : Type} {I : Finset ι}
  {W : ι → Finset (Site L)} {D : ℕ}

theorem dual_bound [NeZero T] (H : Timing s r q V Q b d l₀ w) (hm : l₀ ≤ m)
    (G G' : Programme (Fin Q × Fin b) J R b k₀ j) (hk : 2 ≤ K) (hL : 3 ≤ L) (hh : |h| ≤ 3/8)
    (hn : 2048 ≤ n+1) (hn' : m ≤ n)
    (hb : 16 ≤ b) (ht : 12*T^3 ≤ b)
    (hc : Programme.Regime T R k₀ j k a θ)
    (hε : Real.exp (2*q) * Programme.error T J R k₀ j k a θ ≤ 1/4)
    (hsep : spaced D I W) (hr : 1 ≤ D) (hs : 0 ≤ q) (hs' : 2*q ≤ D)
    (hw : ∀ i ∈ I, (W i).card ≤ V) (e : ∀ i, ↥(touches (W i)) ↪ Edge T) :
    (particles L K n m).massOn (localRate r w h) univ (fun A =>
      flag (∀ i ∈ I, ¬ (H.blocks.calendar.extend hm).prefixPass hk hL (W i)
        (fun z => G.passes (e i) k a θ z ∧ G'.passes (e i) k a θ z) A)) ≤
      2 * Real.exp (I.card * (2-q)) * (particles L K n m).partition (localRate r w h) univ := by
  refine H.prefix_simultaneous hm hk hL hh hn hn' hsep hr hs hs' hw _ (fun i hi =>
    G.both_tests G' (H.rate hn) ?_ hb ht hc hε (e i))
  have he := H.frequency (hw i hi) hn
  exact ⟨div_nonneg (H.rate hn)
    (add_nonneg zero_le_one (load_nonneg _ (H.rate hn))),he.1,he.2⟩

end Timing
end Mott

