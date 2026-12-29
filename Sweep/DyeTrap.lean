module

public import Sweep.DyeFence

/-! # Components missing the common section have a small closed enclosure -/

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


open Wind.Resolvent

theorem planted.trap (ha : B₀.planted ℓ A₀ P c) (hf : B₀.painted ℓ P c f)
    (hx : ample ℓ (B₀.region z))
    (hl : Live (B₀.machine.run c) P z) (hn : f z ≠ B₀.fullShade ℓ A₀ P c f j 0) :
    ∃ C, Wind.Resolvent.Isolated B₀.machine (Wind.Resolvent.mesh (B₀.machine.run c) P) C c ∧ z ∈ C ∧
      ∀ v ∈ C, Near (16*ℓ.b^ℓ.n) (B₀.region z) (B₀.region v) := by
  let F := fun u => flag (Live (B₀.machine.run c) P u ∧ f u ≠ B₀.fullShade ℓ A₀ P c f j 0)
  let U := B₀.openAt (B₀.fullTree ℓ A₀ P c) F 1
  have hb (w) (hw : Walk m U (B₀.node z) w) :
      Near (16*ℓ.b^ℓ.n) (B₀.region z) w.2 := by
    apply ha.bounded hx _ hw
    intro u hs v hv
    dsimp only [F]
    rw [flag_zero (fun h => h.2 (ha.unique hf hs hx hv (by decide) h.1 j))]
    exact not_le.mpr zero_lt_one
  have he (w) (hw : Walk m U (B₀.node z) w) : w.2 ∈ ℓ.blocks :=
    hx _ ((hb w hw).mono (by omega))
  let C := univ.filter (fun u => Live (B₀.machine.run c) P u ∧
    f u ≠ B₀.fullShade ℓ A₀ P c f j 0 ∧ Walk m U (B₀.node z) (B₀.node u))
  have hm (u) : u ∈ C ↔ Live (B₀.machine.run c) P u ∧
      f u ≠ B₀.fullShade ℓ A₀ P c f j 0 ∧ Walk m U (B₀.node z) (B₀.node u) :=
    mem_filter.trans (and_iff_right (mem_univ _))
  have hw (u) (hu : u ∈ C) (v) (hv : Live (B₀.machine.run c) P v)
      (hd : f v = f u) (hg : B₀.machine.Leads u v) : v ∈ C := by
    obtain ⟨h₁,h₂,h₃⟩ := (hm u).mp hu
    exact (hm v).mpr ⟨hv,hd ▸ h₂,ha.1.hop tree_base he
      (le_of_eq (flag_one ⟨h₁,h₂⟩).symm) hg h₃⟩
  have hs (u) (hu : u ∈ C) : B₀.machine.run c u ∈ C := by
    obtain ⟨h₁,_,h₃⟩ := (hm u).mp hu
    exact hw u hu _ ((live_step _ _ _).mpr h₁) (hf u (he _ h₃) h₁).1 ⟨c,rfl⟩
  have ht (u) (hu : B₀.machine.run c u ∈ C) : u ∈ C :=
    follow hu (by rw [Perm.sameCycle_apply_left]) hs
  have hp (i u v) (hu : u ∈ C) (hv : Live (B₀.machine.run c) P v)
      (hi : InputOf B₀.machine i u) (hi' : InputOf B₀.machine i v) : v ∈ C := by
    obtain ⟨h₁,h₂,h₃⟩ := (hm u).mp hu
    have hh := (hf u (he _ h₃) h₁).2.2 i v hi hi' hv
    have hh' := ha.1.reverse_hop tree_base he
      (z := v) (show 1 ≤ F v from le_of_eq (flag_one ⟨hv,by rw [hh]; exact h₂⟩).symm)
      (gate_walk hi' hi) ((hm _).mp (hs _ hu)).2.2
    exact (hm v).mpr ⟨hv,by rw [hh]; exact h₂,hh'⟩
  refine ⟨C,⟨fun u hu => mem_mesh.mpr ((hm u).mp hu).1,fun u => ⟨ht u,hs u⟩,?_⟩,
    (hm z).mpr ⟨hl,hn,.start (B₀.tag z.2).isLt⟩,fun v hv => hb _ ((hm v).mp hv).2.2⟩
  intro i hl hr
  exact ⟨fun h => hp i _ _ h (mem_mesh.mp hr) (.inl rfl) (.inr rfl),
    fun h => hp i _ _ h (mem_mesh.mp hl) (.inr rfl) (.inl rfl)⟩

end Stack
end Atlas
end Mott
