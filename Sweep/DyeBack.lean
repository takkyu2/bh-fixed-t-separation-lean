module

public import Sweep.DyeTerrain
public import Sweep.OrbitClock

/-! # Transporting the invariant back to any observed cut in a good cell -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}

open Cylinder

namespace Stack
variable {B₀ B₁ : Stack ι (Fin m) p N M H} {e : Perm (Port p N M)}
  {A₀ : Fin m → Point → Prop} {ε δ : ℝ} {V : Finset Node} {j : Fin m}

variable {f : Port p N M → ℝ} {o w : Node}


def painted (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H) (P : Finset (Port p N M))
    (c : Toss ι) (f : Port p N M → ℝ) :=
  ∀ z, B₀.region z ∈ ℓ.blocks → DyeAt B₀.machine P c f z

def shadeAt (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H) (A₀ : Fin m → Point → Prop)
    (P : Finset (Port p N M)) (c : Toss ι) (f : Port p N M → ℝ) (j : Fin m) (i : Fin (M+1)) :=
  (B₀.atlas j).dyeLevel ℓ (A₀ j) P c f i

theorem painted.tiles (hf : B₀.painted ℓ P c f) (hm : 0 < M) (j : Fin m) :
    (B₀.atlas j).paints (B₀.localTree ℓ A₀ P c j 0) P c f := by
  intro t x hx
  apply hf
  have h : B₀.tag ((B₀.atlas j).name x) = j := B₀.assign _ _
  rw [region,homeAt,show B₀.tag (t,(B₀.atlas j).name x).2 = j from h]
  let i : Fin (M+1) := ⟨1,by omega⟩
  have hi : i ≠ 0 := fun he => by have := congrArg Fin.val he; simp [i] at this
  have he : (B₀.atlas j).home ((B₀.atlas j).name x) = x :=
    (strip_forest_fit hx i hi).sound.read_at ((mem_tiles ℓ.width).mpr rfl)
  change parent H ((B₀.atlas j).home ((B₀.atlas j).name x)) ∈ _
  rw [he]
  exact (useful_iff.mp hx).1.1

theorem painted.value (hf : B₀.painted ℓ P c f) (hm : 0 < M) (hi : i ≠ 0)
    (hy : Safe H (32*ℓ.B) (B₀.localTree ℓ A₀ P c j 0) y)
    (hl : Live (B₀.machine.run c) P ((B₀.atlas j).mark i y)) :
    f ((B₀.atlas j).mark i y) = B₀.shadeAt ℓ A₀ P c f j i :=
  read_level (hf.tiles hm _) hi ⟨(spine_zero.mp hy.center).spine ℓ.base_pos,hy,hl,unlocked⟩

theorem color_reverse {g : Perm (Port p N M)} (hl : Live g P z) (l : ℕ)
    (hf : ∀ n < l, f (g.symm (back g z n)) = f (back g z n)) :
    Live g P (back g z l) ∧ f (back g z l) = f z := by
  induction l with
  | zero => simpa
  | succ n ih =>
    obtain ⟨hx,hy⟩ := ih (fun i hi => hf i (by omega))
    refine ⟨(live_step _ _ _).mp (by rw [apply_back]; exact hx),?_⟩
    rw [back_add]
    simpa [back] using (hf n (by omega)).trans hy

theorem live_back {g : Perm (Port p N M)} (hl : Live g P z) (l : ℕ) :
    Live g P (back g z l) :=
  (color_reverse (f := fun _ => 0) hl l (fun _ _ => rfl)).1

theorem painted.rewind (hf : B₀.painted ℓ P c f)
    (hp : B₀.Passage ℓ A₀) (hw : 33*ℓ.B ≤ H) (hm : 0 < M)
    (hs : SafeAt m 1 15 (B₀.fullTree ℓ A₀ P c 0) o)
    (hz : Within m R o (B₀.node z)) (hr : R+1 ≤ 15)
    (hl : Live (B₀.machine.run c) P z) :
    ∃ y, Near 1 (B₀.region z) (parent H y) ∧
      Safe H (32*ℓ.B) (B₀.localTree ℓ A₀ P c (B₀.tag z.2) 0) y ∧
      Live (B₀.machine.run c) P ((B₀.atlas (B₀.tag z.2)).mark z.1.1 y) ∧
      f ((B₀.atlas (B₀.tag z.2)).mark z.1.1 y) = f z := by
  let j := B₀.tag z.2
  let F := B₀.atlas j
  have ht₀ := ground_tile hp hs hz (by omega)
  let i : Fin (M+1) := ⟨1,by omega⟩
  have hi : i ≠ 0 := fun hh => by have := congrArg Fin.val hh; simp [i] at this
  have hd : F.OpenSound ℓ.B (B₀.region z) := (strip_forest_fit ht₀.1 i hi).sound
  have hb := ℓ.speed
  obtain ⟨u,hu,he⟩ := venue_at ((mem_tiles ℓ.width).mpr
    (show parent H (B₀.homeAt z) = B₀.region z from rfl)) hd.pad
  let q := back (B₀.machine.run c) z
  have hq : q 0 = (z.1,F.seats (B₀.region z) u) := by
    rw [show q 0 = z from back_zero _ _,seats,Function.comp_apply,he]
    exact Prod.ext rfl ht₀.2
  have aux (l) (h : l ≤ z.1.2.val) :
      ∃ y, Near ℓ.B (B₀.homeAt z) y ∧ q l = (Mott.rewind z.1 l,F.name y) := by
    have hclock : l ≤ serial z.1 := h.trans (by rw [serial_val]; omega)
    have hd' := (short_before (hd.speed z.1.1) z.1.2).short (prior_prefix _ _ h).isInfix
    obtain ⟨v,hv,hs'⟩ := hd.view.location hclock hd' (hu.mono (by omega)) q hq
      (fun l _ => ⟨c,apply_back _ _ _⟩)
    exact ⟨_,he ▸ Interior_near hu hs' (X := B₀.region z) (by omega),hv⟩
  have hsafe (y) (hy : Near ℓ.B (B₀.homeAt z) y) :
      Safe H (32*ℓ.B) (B₀.localTree ℓ A₀ P c j 0) y := by
    intro x hx
    have hu := close_box ℓ.width (hy.trans hx) (by omega)
    have hv := hs _ ((hz.trans (spatial j hu)).mono hr)
    rw [up_one] at hv
    exact tree_cover hv
  have hR := color_reverse (f := f) hl z.1.2.val (by
    intro l hn
    have hl' := live_back hl l
    change Live _ _ (q l) at hl'
    obtain ⟨y,hy,hq'⟩ := aux l hn.le
    have ht := hf.tiles (A₀ := A₀) hm j (Mott.rewind z.1 l) y (hsafe y hy).center
    change DyeAt _ _ _ _ (Mott.rewind z.1 l,F.name y) at ht
    rw [← hq'] at ht
    exact (ht hl').2.1)
  obtain ⟨y,hy,hg⟩ := aux _ le_rfl
  rw [prefix_rewind] at hg
  exact ⟨y,close_box ℓ.width hy (by omega),hsafe y hy,by change Live _ _ (cut _ _,F.name y) ∧ f (cut _ _,F.name y) = _; rw [← hg]; exact hR⟩

end Stack
end Atlas
end Mott
