module

public import Sweep.Outing
public import Sweep.ReturnTest

/-! # Escape of an unpinned cycle, without a union over possible exit sites -/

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


variable [Fintype ι] [NeZero m] {r : ℕ}
  (h : Duplex B₀ B₁ e ℓ A₀ C S ε P) (hf : B₀.Passage ℓ A₀)
  (hd : B₀.Different ℓ A₀)
  (hb : Bands ℓ k r) (hi : m ≤ ℓ.b^k) (hn : 8*(r+1) ≤ n)

include h hf hd hb hi hn

theorem Duplex.outing
    (hz : z.1.2 = 0)
    (hx : ℓ.clear4 k n (Cylinder.pad A₀) (B₀.homeAt z))
    (hr : 0 < r) (hδ : 0 ≤ δ) (hq : ℓ.cost*2 ≤ r*δ^2) (t : ℕ) :
    (fair ι).law.event (fun c => travels (B₀.machine.run c) z t
      (fun v => ¬Near (radius ℓ k n) (B₀.homeAt z) (B₀.homeAt v)) ∧
      ¬Live (B₀.machine.run c) P z) ≤ δ + ℓ.noise k n (ε^3) := by
  let A := fun v => ¬Near (radius ℓ k n) (B₀.homeAt z) (B₀.homeAt v)
  let E := fun c => travels (B₀.machine.run c) z t A ∧ ¬Live (B₀.machine.run c) P z
  let B := B₀.Bad ℓ A₀ P k n z
  have hs : ε^3 ≤ 1/2 := (pow_le_pow_left₀ h.costs.positive.le h.costs.small 3).trans (by norm_num)
  have ht : (fair ι).law.event B ≤ ℓ.noise k n (ε^3) :=
    Layout.noise4 (h.rare hd) hs hb.height
      (hi.trans (Nat.pow_le_pow_right ℓ.base_pos hb.height)) hx
  refine (Weighted.event_mono _ (B := fun c => (E c ∧ ¬ B c) ∨ B c)
    (fun c _ he => or_iff_not_imp_right.mpr fun h' => ⟨he,h'⟩)).trans
    (((fair ι).law.event_or _ _).trans (add_le_add ?_ ht))
  let Y := Mott.outing z t A
  have hh : Y.starts = {z} := rfl
  apply return_test B₀.clock.toBuilt hh _ (fun _ h => h.1.2) hδ
  intro c he
  obtain ⟨w,hw,ha⟩ := outing_dry B₀.clock he.1.1 he.1.2
  have hw' : w.1.2 = 0 := by
    have hc := B₀.clock.stops_on_cut (c := c) (Y := Y) rfl (pulse_cut hz) (mem_singleton_self z)
    rwa [show back _ _ _ = w from ha.target] at hc
  have hP : Y.starts ⊆ insert z P := singleton_subset_iff.mpr (mem_insert_self _ _)
  let I := Y.current B₀.clock.toBuilt hP c
  have hv : Detached B₀ P z (ha.silent I) := by
    refine ⟨fun j => ⟨rfl,pulse_cut hz,rfl,(subset_insert _ _).trans (subset_insert _ _),?_,
      fun hv => ha.kept hv.1⟩,hh,fun _ => ha.silent_out I⟩
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact hw'
    rcases mem_insert.mp hv with rfl|hv
    · exact hz
    exact h.cuts _ hv
  change I.inflow z ≤ δ
  rw [← ha.silent_in I]
  by_contra! hg
  have hp := hδ.trans_lt hg
  obtain ⟨a,ha',hil⟩ := (ha.silent I).high_path hp
  rw [show a = z from mem_singleton.mp ha'] at hil
  have hu := (arc_flow _ hv h.guard hf hb hi hn hz
    (fun j hj => he.1.2 ⟨z,h.guard.fixed j hj,.rfl⟩) hx hw he.2 hp hil).trans hq
  exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hg hδ (by decide : 2 ≠ 0))
    (Nat.cast_pos.mpr hr : 0 < (r:ℝ))).not_ge hu

end Stack
end Atlas
end Mott

