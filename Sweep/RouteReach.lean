module

public import Sweep.RouteDye

/-! # Connectedness in a physical neighbourhood by separation with scalar indicators -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq ι] {p : ℕ}
  {D : Switches ι α} {E : Switches ι β} {Z : Fin p ↪ α} {W : Fin p ↪ β}
  {σ : Toss ι → Wiring p} {u : Toss ι → α → Fin p} {v : Toss ι → β → Fin p}
  {x y : α} {z w : β} {a b : Fin p} {i : ι} {c d : Toss ι}
  {B C P : Finset α} {A T : Finset β}

open Sweep.Chain

variable {L Q J R r M : ℕ} {s : α → Site L} {q₃ : Axis → α → ℝ} {o : Site L}
  {f : α → ℝ} {U : Finset C}

def vicinityAt (s : α → Site L) (o : Site L) (R : ℕ) :=
  univ.filter (fun x => separation o (s x) ≤ R)

@[simp] theorem mem_vicinityAt : x ∈ vicinityAt s o R ↔ separation o (s x) ≤ R :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem step_fare (hb : D.Built) (hc : mesh (D.run c) P = C) {x y : C} (hq : 2 ≤ Q)
    (w : Toss ι) (hw : D.run w x = y.val) :
    1 ≤ Q * (live D C c x y + live D C c y x) := by
  have hn := (live_markov D hb hc).1 y x
  have hh : (1:ℝ)/2 ≤ live D C c x y := by
    have hu := step_choice D hb hc w x.property (hw.symm ▸ y.property)
    rw [hw] at hu
    simp only [live,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,wire,Matrix.of_apply]
    rcases hu with h|h <;> rw [ite_eq_left h.symm] <;> split <;> norm_num
  have hq' : (2:ℝ) ≤ Q := by exact_mod_cast hq
  exact (show (1:ℝ) ≤ 2*(1/2) by norm_num).trans
    (mul_le_mul hq' (hh.trans (le_add_of_nonneg_right hn)) (by norm_num) (by positivity))

def access (D : Switches ι α) (c : Toss ι) (Q : ℕ) (U : Finset C) (x : C) (y : α) :=
  ∃ h : y ∈ C, Sweep.Chain.Connected (live D C c) Q U x ⟨y,h⟩

theorem access_const (hb : D.Built) (hc : mesh (D.run c) P = B) (he : Embedded D s q₃)
    (hq : 2 ≤ Q) (hi : Isolated D B C c) (x : C) (o : Site L) (R : ℕ) :
    constantHere D B s o R
      (fun y => flag (access D c Q (vicinityAt (place s C) o (R+1)) x y)) := by
  intro w y hy hz ht
  refine congrArg flag (propext ?_)
  have ha := sealed_step D hb hc (hi.all_settings hb hc) w hy hz
  have hr : separation o (s (D.run w y)) ≤ R+1 :=
    (sep_triangle _ (s y) _).trans (Nat.add_le_add ht (he.1 w y))
  have hc' := mesh_invariant hi.2.1
  constructor
  · rintro ⟨hz',h⟩
    have hd := step_fare hb hc' (x := ⟨y,ha.mp hz'⟩) (y := ⟨_,hz'⟩) hq w rfl
    rw [add_comm] at hd
    exact ⟨ha.mp hz',Relation.ReflTransGen.tail h ⟨mem_vicinityAt.mpr (Nat.le_succ_of_le ht),hd⟩⟩
  rintro ⟨hy',h⟩
  have hd := step_fare hb hc' (x := ⟨y,hy'⟩) (y := ⟨_,ha.mpr hy'⟩) hq w rfl
  exact ⟨ha.mpr hy',Relation.ReflTransGen.tail h ⟨mem_vicinityAt.mpr hr,hd⟩⟩

theorem agree_path (hb : D.Built) (hc : mesh (D.run c) P = B) (he : Embedded D s q₃)
    (hq : 2 ≤ Q) (hi : Isolated D B C c) (x y : C)
    (ha : ∀ f, constantHere D B s o R f → f y = f x) :
    Sweep.Chain.Connected (live D C c) Q (vicinityAt (place s C) o (R+1)) x y := by
  have hh := ha _ (access_const hb hc he hq hi x o R)
  have ht : access D c Q (vicinityAt (place s C) o (R+1)) x x :=
    ⟨x.property,.refl⟩
  rw [flag_one ht] at hh
  by_contra hu
  rw [flag_zero (fun h => by obtain ⟨_,he⟩ := h; exact hu he)] at hh
  exact zero_ne_one hh

end Mott.Wind.Resolvent
