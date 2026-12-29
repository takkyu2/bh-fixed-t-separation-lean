module

public import Sweep.BlurRead

/-! # A bounded local proxy for the pinned current -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


open Patch
variable {R k j l : ℕ} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d}

set_option exponentiation.threshold 200000
variable {b : ℕ}



def preview (j c : ℕ) (i : Axis) (x : Root τ L K n m d) :=
  if census x ≤ c then stream x.2.book.floorSite (x.2.book.floorStep i)
    (lasting (route x.2) (j^8000)) x.1 else 0

theorem preview_bounded (j c : ℕ) (i : Axis) (x : Root τ L K n m d) :
    |preview j c i x| ≤ c := by
  rw [preview]
  split
  · rename_i h
    exact (stream_size (q := x.2.book.floorStep i) _
      (fun z => disp_bound x.2.book i z) _ _).trans (Nat.cast_le.mpr h)
  rw [abs_zero]
  positivity

theorem preview_read (hr : j^8000+5 ≤ R) (c : ℕ) (i : Axis) :
    ReadsAt R (τ := τ) (K := K) (n := n) (m := m) (d := d)
      (fun _ _ => preview j c i) := by
  intro L M iL iM hl hm x y he
  have ht := at_lens he hr
  have hs := ht.toRelay.lasting (show 0+j^8000 ≤ j^8000 by omega)
  change preview j c i x = preview j c i y
  rw [preview,preview,census_eq he (by omega)]
  split
  · exact (ht.pair.sub _ _).sum (ht.fibreOn hs) (ht.toRelay.flip.fibreOn (ht.alike hs))
      fun z _ w _ e => ht.value e i
  rfl

omit [NeZero L] in
theorem stream_same {X : Type} (s : X → Site L) (q : X → ℝ) {A B : Finset X}
    (u : Site L) (h : ∀ z, s z = u → (z ∈ A ↔ z ∈ B)) :
    stream s q A u = stream s q B u := by
  let F := fun z : X => if s z = u then q z else 0
  have he (T : Finset X) : stream s q T u = ∑ z ∈ T with s z = u, q z := by
    rw [stream,sum_filter,sum_filter]
    exact sum_attach T F
  rw [he,he]
  exact sum_congr (by ext z; simp only [mem_filter]; exact and_congr_left (h z))
    (fun _ _ => rfl)

end Mott.Scene
