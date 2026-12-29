module

public import Sweep.StripCharts
public import Sweep.WeekTrials

/-! # The cost of a bad chart on a specified strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas
variable {L H K p d n m N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable {τ : Type} [NeZero L] {X Z x : Point} {i : Axis} {g : Garden H L}
  {s t δ : Site L} {ℓ : Layout H} {A : Point → Prop}

open Calendar
variable [NeZero K] [NeZero (3*H)]
  {Q V : ℕ} {s₀ q D r h w : ℝ}


variable {κ l₀ : ℕ}

def stripAt (ℓ : Layout H) (g : Garden H L) (δ : Site L)
    (E : Weeks κ l₀ m) (b' : Fin (κ+1)) (cal : Calendar (Fin Q × Fin b) l₀ d) (hk : 2 ≤ K) (hL : 3 ≤ L)
    (G G' : Programme (Fin Q × Fin b) (M+1) R b k₀ j) (θ : ℝ) (z : Film (Site L) K n m) :=
  Book.examined ℓ g δ E (E.book cal) hk hL b' G G' θ (pieces (cubicGraph L) z)

variable (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
  (hp : p ≤ K) (hv : P.Projected K D) (hd : 0 ≤ D)
  (T : Timing s₀ r q V Q b d l₀ w) (E : Weeks κ l₀ m) (b' : Fin (κ+1))
  (hl : 2*H ≤ l₀+1) (hk : 2 ≤ K) (hL : 3 ≤ L)
  (hn : 2048 ≤ n+1) (hm : m ≤ n)
  (garden : Garden H L) (δ : Site L) (hz : ℓ.zoned L)
  (hu : Outlook ℓ M R b k₀ j V θ q ε) (hext : extraTest ℓ M R b k₀ j θ q)
  (G G' : Programme (Fin Q × Fin b) (M+1) R b k₀ j)
include hp hv hd hn hm hz hu hl hext

theorem stripSeparated {I : Finset Point} (hi : Separated I) :
    (P.histories K).event (misses (stripAt ℓ garden δ E b' T.blocks.calendar hk hL G G' θ) I) ≤
      D*(ε^8192)^I.card := by
  by_cases he : I ⊆ ℓ.blocks
  swap
  · obtain ⟨X,hx,hx'⟩ := not_subset.mp he
    rw [event_none (fun z hh => hh X hx (fun h => (hx' h).elim))]
    exact mul_nonneg hd (pow_nonneg (by positivity) _)
  have hs : Weeks.Split H I (fun X => (sceneAt garden δ X).window) (fun _ => b') :=
    fun X hx Y hy hn => Or.inl (local_far (hz _ (he hx)) (hz _ (he hy)) (hi _ hx _ hy hn))
  have hh := T.stack_bound E hl G G' hk hL P.offset hn hm hu.many hu.edges hu.regime hext hs
    garden.side hu.nonneg hu.apart (fun X _ => (sceneAt garden δ X).size.trans hu.space)
    (fun X => (sceneAt garden δ X).lens)
  have hx := P.history_bound hp hv _ (Real.exp_pos _).le hh
  refine le_trans ((P.histories K).event_mono ?_) (hx.trans ?_)
  · intro z _ hf X hx ht
    exact hf X hx (fun _ => ht)
  rw [Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hu.rare _) hd

theorem stripRare (hc : Costs ℓ M C S ε) (a : ℕ) :
    Rare ℓ.b ℓ.n a (P.histories K)
      (stripAt ℓ garden δ E b' T.blocks.calendar hk hL G G' θ) D (ε^15) :=
  rare_of_separated ℓ.base_pos hd hc.positive (hc.small.trans (by norm_num)) hc.forks
    fun _ _ hi => stripSeparated P hp hv hd T E b' hl hk hL hn hm garden δ hz hu hext G G' hi


end Mott.Wind

