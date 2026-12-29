module

public import Sweep.MarkModes

/-! # Low-frequency summation for the exact marked identity -/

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

def scan (R : ℝ) (F : Axis → Site L → Bool → ℝ) :=
  ∑ i, ((L^3:ℕ):ℝ)⁻¹ * ∑ k ∈ low L R, Sweep.Current.green k * ∑ e, F i k e

omit [NeZero L] in
theorem scan_add (R : ℝ) (F H : Axis → Site L → Bool → ℝ) :
    scan R (fun i k e => F i k e + H i k e) = scan R F + scan R H := by
  simp only [scan,sum_add_distrib,mul_add]

omit [NeZero L] in
theorem scan_mul (R a : ℝ) (F : Axis → Site L → Bool → ℝ) :
    scan R (fun i k e => a * F i k e) = a * scan R F := by
  simp only [scan,mul_sum,mul_left_comm a]

theorem scan_mono {F H : Axis → Site L → Bool → ℝ}
    (he : ∀ i k e, F i k e ≤ H i k e) : scan R F ≤ scan R H :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun e _ => he i k e) (green_pos k).le) (by positivity)

omit [NeZero L] in
theorem scan_eval {Ω : Type} (W : Weighted Ω) (R : ℝ) (F : Ω → Axis → Site L → Bool → ℝ) :
    W.eval (fun a => scan R (F a)) = scan R (fun i k e => W.eval (fun a => F a i k e)) := by
  simp only [scan,Weighted.eval_sum,Weighted.eval_mul]

def tested (R : ℝ) (s : α → Site L) (q₃ : Axis → α → ℝ) (H : (α → ℝ) → ℝ) :=
  scan R fun i k e => H (modeR s (q₃ i) k e)

def partialMass (R : ℝ) (s : α → Site L) (q₃ : Axis → α → ℝ) (B : Finset α) :=
  tested R s q₃ fun q => flow q B ^ 2

theorem mass_test (hs : Covers D S) (hb : D.Built) (hr : ∀ z, S.p z = r)
    (R : ℝ) (s : α → Site L) (q₃ : Axis → α → ℝ) (Q : ℕ) :
    ((blend ι S).eval fun a => partialMass R s q₃ (kept D a)) ≤
    ((blend ι S).eval fun a => tested R s q₃ (account D S Q a.1 (marks a.2))) := by
  unfold partialMass tested
  rw [scan_eval,scan_eval]
  exact scan_mono fun i k e => mark_power D S hs hb hr Q _

theorem scan_const (L : ℕ) [NeZero L] (R : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    scan R (fun _ (_ : Site L) _ => a) ≤ 48018 * a := by
  simp only [scan,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,← sum_mul,
    show Fintype.card Axis = 3 from Fintype.card_fin 3,Nat.cast_ofNat]
  have hv : 0 < ((L^3:ℕ):ℝ) := by have := NeZero.pos L; positivity
  have hh := (sum_le_sum_of_subset_of_nonneg (subset_univ (low L R)) (fun k _ _ =>
    (green_pos k).le)).trans (full_mass L)
  calc
    _ ≤ 3 * (((L^3:ℕ):ℝ)⁻¹ * (8003 * ((L^3:ℕ):ℝ) * (2*a))) := by gcongr
    _ = _ := by field_simp; ring

end Mott.Wind.Resolvent
