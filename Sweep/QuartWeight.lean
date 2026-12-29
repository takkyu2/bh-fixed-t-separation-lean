module

public import Sweep.QuartFourth
public import Sweep.CoilTotal

/-! # A single quadratic form for the physical displacement and the long waves -/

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


open Sweep.Chain

variable {L Q : ℕ} {r : ℝ}

variable {s : α → Site L} {q₃ : Axis → α → ℝ} {J t : ℕ}

variable [NeZero L] {N m : ℕ} {R : ℝ}

open Sweep.Current
variable {δ : ℝ} {i : Axis}

def quartModes (s : α → Site L) (q₃ : Axis → α → ℝ) (R : ℝ) (i : Axis) (hδ : 0 ≤ δ) :
    TestSet α where
  Ω := Option (Axis × ↥(low L R) × Bool)
  law := {
    dom := univ
    w := fun a => match a with
      | none => δ
      | some (_,k,_) => ((L^3:ℕ):ℝ)⁻¹ * Sweep.Current.green k.val
    nonneg := by
      rintro (_ | ⟨j,k,e⟩) _
      · exact hδ
      exact mul_nonneg (by positivity) (green_pos k.val).le }
  probe a := match a with
    | none => q₃ i
    | some (j,k,e) => modeR s (q₃ j) k.val e

omit [Fintype α] in
theorem quart_modes (s : α → Site L) (q₃ : Axis → α → ℝ) (R : ℝ) (i : Axis) (hδ : 0 ≤ δ)
    (F : (α → ℝ) → ℝ) :
    (quartModes s q₃ R i hδ).weigh F = δ * F (q₃ i) + tested R s q₃ F := by
  simp only [TestSet.weigh,Weighted.eval,quartModes,Fintype.sum_option,
    Fintype.sum_prod_type,tested,scan]
  refine congrArg (δ * F (q₃ i) + ·) (sum_congr rfl fun j _ => ?_)
  simp only [mul_sum,mul_assoc]
  conv_rhs => rw [← sum_attach,attach_eq_univ]

omit [Fintype α] in
theorem quart_mass (s : α → Site L) (q₃ : Axis → α → ℝ) (R : ℝ) (i : Axis) (hδ : 0 ≤ δ)
    (B : Finset α) :
    (quartModes s q₃ R i hδ).mass B = δ * flow (q₃ i) B ^ 2 + partialMass R s q₃ B :=
  quart_modes s q₃ R i hδ _

theorem quart_full (hs : Crowded s Q) (hq : ∀ i z, |q₃ i z| ≤ 1)
    (R : ℝ) (i : Axis) (hδ : 0 ≤ δ) (B : Finset α) :
    chargeMass s q₃ B ≤ (quartModes s q₃ R i hδ).mass B + 3*R^2 * (Q:ℝ)^2 * (L:ℝ)^3 := by
  rw [quart_mass]
  exact (high_vector R hs hq B).trans (add_le_add
    (le_add_of_nonneg_left (by positivity)) le_rfl)

omit [Fintype α] in
theorem quart_single (s : α → Site L) (q₃ : Axis → α → ℝ) (R : ℝ) (i : Axis) (hδ : 0 ≤ δ)
    (B : Finset α) : δ * flow (q₃ i) B ^ 2 ≤ (quartModes s q₃ R i hδ).mass B := by
  rw [quart_mass]
  refine le_add_of_nonneg_right ?_
  simp only [partialMass,tested,scan]
  exact sum_nonneg fun _ _ => mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => mul_nonneg (green_pos _).le (sum_nonneg fun _ _ => sq_nonneg _))

end Mott.Wind.Resolvent
