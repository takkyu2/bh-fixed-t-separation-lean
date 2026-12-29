module

public import Sweep.BeadMatch
public import Sweep.FoldBoard

/-! # Restoring the section-labeled moments after removing inactive parts of the wiring -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero (3*H)] [NeZero p] [DecidableEq τ]
  (ha : B.Aligned π) (g : Garden H L) (off : Site L) (w : Fin (k+1) → Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A₀ : Fin (k+1) → Point → Prop}


open Stack Wind.Resolvent Sweep.Chain
variable {D : Calendar τ l₀ d} {c : Toss B.Mark} {l F m₀ : ℕ}


variable {a₁ a₂ : Fin p}
  {V : Toss B.Mark → Port ((k+1)*p) N M → Fin p}

variable [Fintype τ] {P : Finset (activeFilm B)} {x : activeFilm B} {o : Site L}

open Cylinder Wind.Scale Short
variable {η : ℝ} {m₁ : ℕ} {u : Cutoffs}
variable (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε)


open Wind Wind.Recorder
variable {H₀ : ℕ} {r₀ : ℝ}

variable {t β : ℝ}


def beadRead (L e : ℕ) (t β : ℝ) (q : Port p n m → ℝ) (π : Reel p n m) :=
  Bead.deviation (L^2) (L^3 / Nat.log 2 L) t (Mott.turn π) +
    β * ((L:ℝ)^2 * Recorder.through Recorder.squares (fun j => ((j:ℝ)/p)^e) (sectionAt (0,0)) q (dial π))

def beadBoard (hr : 0 < r₀) (hs : r₀ ≤ 1/2) (π : Reel p n m) (i : Axis)
    (t β : ℝ) (e : ℕ) :=
  Bead.target (smallCircuit B π) (uniformPins _ hr hs) (rowLabel B)
    (currents (disp B) (activeFilm B) i) t β e

omit [NeZero L] [NeZero (3*H)] in
theorem bead_section (π : Reel p n m) (c : Toss B.Mark) :
    SectionOf ((smallCircuit B π).run c) (Mott.turn (B.contacts.replace c π)) (rowLabel B) := by
  intro i j
  change (reduced ((B.contacts.circuit π).run c) _).SameCycle _ _ ↔ _
  rw [reduced_same,Contacts.circuit_run]
  exact dial_section _ _ _

omit [NeZero L] [NeZero (3*H)] [DecidableEq τ] in
theorem bead_read (hf : B.chart.Follows π) (i : Axis) (e : ℕ) :
    Lace.traceMoment (reduced (dial π) (activeFilm B)) (Bead.label (rowLabel B))
      (currents (disp B) (activeFilm B) i) e =
    (L:ℝ)^2 * Recorder.through Recorder.squares (fun j => ((j:ℝ)/p)^e) (sectionAt (0,0))
      (filmD B.slots (seam i) B.z) (dial π) := by
  rw [Bead.section_trace]
  simp only [Recorder.through,Recorder.squares,jet_square]
  rw [← clip_sum (B.active_hits π),mul_sum]
  refine sum_congr rfl fun A hA => ?_
  have hx : sectionLabels (rowLabel B) (clip (activeFilm B) A) =
      sectionLabels (sectionAt (0,0)) A := by
    ext x
    rw [mem_section,mem_section,clip_mem]
    rfl
  have hc : (∑ z ∈ clip (activeFilm B) A, currents (disp B) (activeFilm B) i z)^2 =
      (L:ℝ)^2*(∑ z ∈ A, filmD B.slots (seam i) B.z z)^2 := by
    refine (clip_cost (off_disp B i) A).trans ?_
    have he := loop_sum hA (fun z => ((B.chart.site z i).val:ℝ))
    unfold Chart.Follows at hf
    simp only [hf] at he
    unfold Wind.cost disp
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,he,add_sub_cancel_right,mul_pow]
  rw [hx,hc]; ring

omit [NeZero L] [NeZero (3*H)] in
theorem bead_initial (hf : B.chart.Follows π) (i : Axis) (t β : ℝ) (e : ℕ) :
    (fair B.Mark).law.eval (fun c => beadRead L e t β (filmD B.slots (seam i) B.z)
      (B.contacts.replace c π)) =
    Bead.initial (smallCircuit B π) (rowLabel B) (currents (disp B) (activeFilm B) i)
      (fun c => Mott.turn (B.contacts.replace c π)) t β e (L^2) (L^3/Nat.log 2 L) := by
  unfold beadRead Bead.initial Lace.moment
  rw [Weighted.eval_add,Weighted.eval_mul]
  congr 2
  refine Weighted.eval_congr _ fun c _ => ?_
  change _ = Lace.traceMoment (reduced ((B.contacts.circuit π).run c) _) _ _ _
  rw [Contacts.circuit_run,B.bead_read (B.contacts.change_follows _ hf)]

end Book

end Mott
