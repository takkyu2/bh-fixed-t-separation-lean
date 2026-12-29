module

public import Sweep.MarkPolar

/-! # Real Fourier projections of every retained physical current -/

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

open Sweep.Current Sweep.Bose

variable [NeZero L] {R : ℝ} {m : ℕ}

open Spray

variable (S : Spray α)

def modeR (s : α → Site L) (q : α → ℝ) (k : Site L) (e : Bool) (z : α) :=
  sectionR e ((q z:ℂ) * wave (s z) k)

omit [Fintype α] [NeZero L] in
theorem modeR_mul (s : α → Site L) (q : α → ℝ) (k : Site L) (e : Bool) (z : α) :
    modeR s q k e z = q z * sectionR e (wave (s z) k) := by
  cases e <;> simp [modeR,sectionR]

omit [Fintype α] [NeZero L] in
theorem modeR_size (s : α → Site L) (hq : ∀ z, |q z| ≤ 1) (k : Site L) (e : Bool) (z : α) :
    |modeR s q k e z| ≤ 1 := by
  have h : |sectionR e (wave (s z) k)| ≤ ‖wave (s z) k‖ := by
    cases e
    · exact Complex.abs_im_le_norm _
    exact Complex.abs_re_le_norm _
  rw [norm_wave] at h
  rw [modeR_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) h).trans (hq z)

omit [Fintype α] [NeZero L] in
theorem flow_wave (s : α → Site L) (q : α → ℝ) (B : Finset α) (k : Site L) (e : Bool) :
    flow (modeR s q k e) B =
      sectionR e (Sweep.Current.spectrum (collect (place s B) (fun z => q z)) k) := by
  rw [Sweep.Current.spectrum,show (fun x => wave x k * collect (place s B) (fun z => q z) x) =
    (fun x => collect (place s B) (fun z => q z) x * wave x k) from funext fun _ => mul_comm _ _]
  rw [collect_pair _ _ (fun x => wave x k),← datum_sum]
  cases e <;> simp only [sectionR,modeR,place,datum,Complex.re_sum,Complex.im_sum,
    Bool.false_eq_true,↓reduceIte]

omit [Fintype α] [NeZero L] in
theorem modeR_sq (s : α → Site L) (q : α → ℝ) (B : Finset α) (k : Site L) :
    ∑ e, flow (modeR s q k e) B ^ 2 =
      ‖Sweep.Current.spectrum (collect (place s B) (fun z => q z)) k‖^2 := by
  simp [flow_wave,sectionR,Sweep.Current.norm_square]

omit [NeZero L] in
theorem modeR_tilt (r : ℝ) (s : α → Site L) (q₃ : Axis → α → ℝ) (A : Finset α)
    (i : Axis) (k : Site L) (e : Bool) :
    kernelTrace D S A (modeR s (q₃ i) k e) -
        principal S r A * flow (modeR s (q₃ i) k e) A =
      flow (modeR s (tiltVector D S r A q₃ i) k e) A := by
  rw [kernelTrace,flow,flow,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by simp only [modeR_mul,tiltVector]; ring

end Mott.Wind.Resolvent
