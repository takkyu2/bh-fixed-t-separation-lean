module

public import Sweep.WeekTrials
public import Sweep.ShiftMake

/-! # Spacetime rarity under projection for every translated clock -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

variable {τ : Type} {p d K : ℕ} [NeZero K]

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable [NeZero L] [NeZero (3*H)]

open Atlas
variable {r h w : ℝ} {ℓ : Layout H}
open Calendar
variable {Q V : ℕ} {s q D : ℝ}
  {T : Timing s r q V Q b d m w}


variable {l₀ : ℕ}


variable {κ : ℕ}
open Cylinder
open scoped Fin.NatCast

def Atlas.Layout.shiftOutcome (ℓ : Layout H) (garden : Garden H L) (off : Site L)
    (E : Weeks κ l₀ m) (cal : Calendar (Fin Q × Fin b) l₀ d) (hk : 2 ≤ K) (hL : 3 ≤ L)
    (G G' : Programme (Fin Q × Fin b) (M+1) R b k₀ j) (θ : ℝ)
    (z : Film (Site L) K n m) :=
  Book.shiftedTest ℓ E garden off (E.book cal) hk hL G G' θ (pieces (cubicGraph L) z)

namespace MeshLaw
variable (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
  (hp : p ≤ K) (hv : P.Projected K D) (hd : 0 ≤ D)
  (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hl : 2*H ≤ l₀+1) (hk : 2 ≤ K) (hL : 3 ≤ L)
  (hn : 2048 ≤ n+1) (hm : m ≤ n)
  (garden : Garden H L) (off : Site L) (hz : ℓ.zoned L)
  (hu : Outlook ℓ M R b k₀ j V θ q ε)
  (hext : extraTest ℓ M R b k₀ j θ q)
  (G G' : Programme (Fin Q × Fin b) (M+1) R b k₀ j)
include hp hv hd hl hn hm hz hu hext


theorem shift_separated {I : Finset Node} (hi : Cylinder.Apart (κ+1) I) :
    (P.histories K).event (absent (fun z => Cylinder.pad (ℓ.shiftOutcome garden off E T.blocks.calendar hk hL G G' θ z)) I) ≤
      D*(ε^8192)^I.card := by
  by_cases he : ∀ X ∈ I, X.2 ∈ ℓ.blocks
  swap
  · push Not at he
    obtain ⟨X,hx,hx'⟩ := he
    rw [event_none (fun z hh => hh X hx (fun _ _ h => (hx' h).elim))]
    exact mul_nonneg hd (pow_nonneg (by positivity) _)
  let F := fun X : Node => (X.1 : Fin (κ+1))
  have ht (X : Node) (hX : X ∈ I) : (F X).val = X.1 := by
    rw [show (F X).val = _ from Fin.val_natCast X.1 (κ+1),Nat.mod_eq_of_lt (hi.range _ hX)]
  have hs : Weeks.Split H I (fun X => (Wind.sceneAt garden off X.2).window) F := by
    intro X hx Y hy hn
    rcases eq_or_ne X.1 Y.1 with h|h
    · refine Or.inl (Wind.local_far (hz _ (he _ hx)) (hz _ (he _ hy)) ?_)
      exact hi.spatial X.1 X.2 (Cylinder.mem_column.mpr hx) Y.2
        (Cylinder.mem_column.mpr (by rw [h]; exact hy)) (fun h' => hn (Prod.ext h h'))
    exact Or.inr (by rw [ht _ hx,ht _ hy]; exact hi.clock _ hx _ hy h)
  have hh := T.stack_bound E hl G G' hk hL P.offset hn hm hu.many hu.edges hu.regime hext hs
    garden.side hu.nonneg hu.apart (fun X _ => (Wind.sceneAt garden off X.2).size.trans hu.space)
    (fun X => (Wind.sceneAt garden off X.2).lens)
  have hx := P.history_bound hp hv _ (Real.exp_pos _).le hh
  refine le_trans ((P.histories K).event_mono ?_) (hx.trans ?_)
  · intro z _ hf X hx ht'
    refine hf X hx (fun j hj _ => ?_)
    rw [show j = F X from Fin.ext (hj.trans (ht _ hx).symm)]
    exact ht'
  rw [Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hu.rare _) hd

theorem shift_rare (hc : Costs ℓ M C S ε) (a : ℕ) :
    Scarcity ℓ.b ℓ.n a (P.histories K)
      (fun z => Cylinder.pad (ℓ.shiftOutcome garden off E T.blocks.calendar hk hL G G' θ z)) D (ε^3) :=
  from_apart ℓ.base_pos hd hc.positive (hc.small.trans (by norm_num)) hc.forks
    fun _ _ hi => P.shift_separated hp hv hd T E hl hk hL hn hm garden off hz hu hext G G' hi

theorem shift_roof (hc : Costs ℓ M C S ε) :
    (P.histories K).event (fun z => ¬canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad
      (ℓ.shiftOutcome garden off E T.blocks.calendar hk hL G G' θ z))) ≤
      upperLoss ℓ.b ℓ.d ℓ.n D (ε^3) :=
  (P.shift_rare hp hv hd T E hl hk hL hn hm garden off hz hu hext G G' hc 1).roof _ _

end MeshLaw
end Mott
