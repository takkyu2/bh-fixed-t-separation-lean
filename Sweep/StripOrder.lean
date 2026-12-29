module

public import Sweep.MarkedLayer

/-! # Ordering all trials between consecutive openings within one strip -/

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
  {v v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

variable (D : Signal B)


structure StripOrder (B : Book (Fin (κ+1) × τ) L K n m p d)
    (E : Weeks κ l₀ m) (α : Stamp N M ≃ τ) : Prop where
  full : orderOK B α
  frame : B.Framed E
  slot : ∀ b h, E.slot b (onset B α b h).1

omit [NeZero L] [NeZero p] [Fintype τ] [DecidableEq τ] in
theorem order_of_book {A : Calendar τ l₀ d}
    (he : B.cal = E.book A) (ha : StrictMono (fun i => A.layer (α (finProdFinEquiv.symm i)))) :
    StripOrder B E α := by
  refine ⟨by rw [orderOK,he]; exact E.ordered A α ha,B.framed E he,fun b h => ?_⟩
  rw [onset,he]; exact E.at_time _ _

namespace StripOrder
variable (ho : StripOrder B E α)

section
omit [NeZero L] [NeZero p] [Fintype τ] [DecidableEq τ]

theorem loc (he : B.trial j = (b,α h)) :
    (B.path j).a.1 = (onset B α b h).1 :=
  congrArg B.cal.layer he

include ho

theorem layer (b : Fin (κ+1)) (ht : serial h < serial k) :
    (onset B α b h).1 < (onset B α b k).1 := by
  have he := ho.full (show Lane.indexAt b h < Lane.indexAt b k by
    rw [Fin.lt_def,Lane.index_val,Lane.index_val]; omega)
  simp only [Lane.ordered_at] at he
  exact he

theorem rising (b : Fin (κ+1)) (ht : serial h < serial k) :
    serial (onset B α b h) < serial (onset B α b k) := serial_lt (ho.layer b ht)

theorem catches (ht : serial h + 1 = serial k)
    (hl : serial (onset B α b h) ≤ serial (B.path j).a)
    (hu : serial (B.path j).a < serial (onset B α b k)) : B.trial j = (b,α h) := by
  have he := E.between (t := onset B α b k) (ho.slot b k)
    (((E.in_slot (t := onset B α b h) (ho.slot b h)).1).trans hl) hu.le
  have hb : B.group j = b := E.single (B.start_slot E ho.frame j) he
  let t := α.symm (B.trial j).2
  have hh : B.trial j = (b,α t) := Prod.ext hb (α.apply_symm_apply _).symm
  have h₁ : serial h ≤ serial t := by
    by_contra! hn
    have hp := ho.layer b hn
    rw [← loc hh] at hp
    exact not_lt_of_ge (layer_le_of_serial hl) hp
  have h₂ : serial t < serial k := by
    by_contra! hn
    have hm := opens_before (onset B α b t) (B.path j).a (loc hh).symm rfl
    apply not_le_of_gt hu
    rcases eq_or_lt_of_le hn with hx|hx
    · rwa [serial_injective hx]
    exact (ho.rising b hx).le.trans hm
  rwa [← show t = h from serial_injective (by omega)]

theorem before_next (ht : serial h + 1 = serial k) (hj : B.trial j = (b,α h)) :
    serial (B.path j).a < serial (onset B α b k) := by
  apply serial_lt
  rw [loc hj]
  exact ho.layer b (by omega)

end
end StripOrder
end Mott.Wind.Signal

