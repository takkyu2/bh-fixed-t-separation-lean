module

public import Sweep.BraidSignal

/-! # An involution at an oriented contact preserves both stopped visits -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}




def twistInput (D : Switches ι α) (z : α) (c : Toss ι) :=
  if h : ∃ i, z = D.left i ∨ z = D.right i then Probe.turn h.choose c else c

omit [Fintype α] in
theorem twist_twice (z : α) (c : Toss ι) :
    twistInput D z (twistInput D z c) = c := by
  unfold twistInput
  split <;> simp

omit [Fintype α] in
theorem twist_average (z : α) (F : Toss ι → ℝ) :
    (fair ι).law.eval (fun c => F (twistInput D z c)) = (fair ι).law.eval F := by
  unfold twistInput
  by_cases h : ∃ i, z = D.left i ∨ z = D.right i
  · simp only [dite_eq_left h]
    exact Probe.turn_avg _ _
  simp only [dite_eq_right h]

theorem twist_flip (hb : D.Built) (h : z ≠ mate D z) (c : Toss ι) :
    FlipAt (D.run c) (D.run (twistInput D z c)) z (mate D z) := by
  have hh : ∃ i, z = D.left i ∨ z = D.right i := by
    rcases split_at D univ z with ha|⟨i,_,_,ht⟩
    · exact (h (mate_single D hb ha).symm).elim
    exact ⟨i,ht⟩
  rw [twistInput,dite_eq_left hh]
  have ht := Probe.turn_at D hh.choose c
  obtain ⟨h₁,h₂⟩ := mate_pair D hb hh.choose
  rcases hh.choose_spec with hz|hz
  · exact (show FlipAt (D.run c) (D.run (Probe.turn hh.choose c)) z (mate D z) by
      simpa only [← hz] using (show FlipAt (D.run c) (D.run (Probe.turn hh.choose c))
        (D.left hh.choose) (mate D (D.left hh.choose)) by rw [h₁]; exact ht))
  simpa only [← hz] using (show FlipAt (D.run c) (D.run (Probe.turn hh.choose c))
    (D.right hh.choose) (mate D (D.right hh.choose)) by rw [h₂]; exact ht.swap)

def encounter (P : Finset α) (n : ℕ) (x y z : α) (c : Toss ι) :=
  z ∈ Mott.Marks.start (D.run c) P n x ∧ mate D z ∈ Mott.Marks.start (D.run c) P n y

theorem encounter_flip (hb : D.Built) (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y)
    (h : encounter D P n x y z c) :
    FlipAt (D.run c) (D.run (twistInput D z c)) z (mate D z) := by
  exact twist_flip D hb (z := z) (fun he => disjoint_left.mp (Mott.Marks.separate hx hy hn)
    h.1 (he.symm ▸ h.2)) c

theorem encounter_preserved (hb : D.Built) (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y)
    (h : encounter D P n x y z c) : encounter D P n x y z (twistInput D z c) := by
  have he := encounter_flip D hb hx hy hn h
  exact ⟨start_flip he hx hy h.1 h.2 hn,start_flip he.swap hy hx h.2 h.1 hn.symm⟩

end Mott.Wind.Resolvent
