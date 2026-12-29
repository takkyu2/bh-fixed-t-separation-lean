module

public import Sweep.TetherRows

/-! # Pulling back anchored values through a partial pairing -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Sweep.Chain Patch Scene Scene.Trial
open scoped Fin.NatCast
variable {L M R j k b : ℕ} [NeZero L] [NeZero M]
  {hl : width R ≤ L} {hm : width R ≤ M}
  {o u v : Site L} {a w : Site M}
  {X Y : Type} [Fintype X] [Fintype Y] {s : X → Site L} {t : Y → Site M}
  {H : X → Y → Prop} {x z : X} {y p : Y} {K : Matrix X X ℝ} {G : Matrix Y Y ℝ}


def replay (H : X → Y → Prop) (f : Y → ℝ) (x : X) := ∑ y, if H x y then f y else 0

omit [Fintype X] in
theorem Pairing.value (h : Pairing H) (f : Y → ℝ) (e : H x y) :
    replay H f x = f y := by
  unfold replay
  rw [sum_eq_single_of_mem y (mem_univ _),ite_eq_left e]
  exact fun z _ hz => ite_eq_right (fun he => hz ((h he e).mp rfl))

theorem balance_shift (hk : Markov K) (f : X → ℝ) (c : ℝ) (x : X) :
    balanceAt K (fun y => f y-c) x = balanceAt K f x := by
  simp only [balanceAt,mulVec,dotProduct,transpose_apply,mul_sub,sum_sub_distrib,← sum_mul,
    hk.2.2,one_mul,sub_sub_sub_cancel_right]

theorem Tether.anchored (h : Tether hl hm s t o a j H)
    (hk : Markov K) (hg : Markov G) (hs : UnitRange K s) (ht : UnitRange G t)
    (hr : EqualRows (distAt s o) j H K G) (e : H x y) (hx : distAt s o x + 2 ≤ j)
    (f : Y → ℝ) (c : ℝ) :
    balanceAt K (replay H (fun w => f w-c)) x = balanceAt G f y := by
  rw [← balance_shift hg f c y,balanceAt,balanceAt,h.pair.value _ e]
  exact congrArg (_ - ·) (h.columns hk hg hs ht hr e hx fun _ _ ep => h.pair.value _ ep)

theorem Tether.sum (h : Tether hl hm s t o a j H)
    (hu : separation 0 u ≤ j) (hj : j ≤ R)
    {f : X → ℝ} {g : Y → ℝ} (hf : ∀ ⦃z w⦄, H z w → f z = g w) :
    collectAt s f (o+u) = collectAt t g (a+mirror hl hm u) :=
  h.pair.sum (h.complete hu hj) (h.whole hu hj) fun _ _ _ _ e => hf e

theorem Tether.count (h : Tether hl hm s t o a j H)
    (hu : separation 0 u ≤ j) (hj : j ≤ R) :
    #(univ.filter fun x => s x = o+u) = #(univ.filter fun y => t y = a+mirror hl hm u) :=
  h.pair.card (h.complete hu hj) (h.whole hu hj)

end Mott.Spatial
