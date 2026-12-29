module

public import Sweep.BaseField

/-! # Unrestricted physical current in the propagator of the exact event series -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Full
set_option synthInstance.maxSize 512

open scoped Matrix.Norms.Operator
open NormedSpace

variable {L K n m : ℕ} {r B t : ℝ}


open Resolvent (bondField bond_diag bond_edge)
open Sweep.Current (draw oriented line)

theorem raw_event (hL : 3 ≤ L) (i : Axis) (f : Site L → ℝ)
    (x : Named L) (e : Event L) (he : rate r B x e ≠ 0) :
    raw (L^3) (bondField i f) univ x (advance x e) = draw (oriented i f) e := by
  cases e with
  | none => simp [raw,advance,draw]
  | some z =>
    have hx : x z.2 = src z.1 := by
      by_contra hn
      exact he (by simp [rate,hn])
    rw [raw,sum_eq_single_of_mem z.2 (mem_univ _)]
    · simp [advance,draw,hx,bond_edge hL]
    intro j _ hj
    simp [advance,hj]

theorem line_cons (q : Event L → ℝ) (e : Event L) (w : Word L n) :
    line q (Fin.cons e w) = q e + line q w := by
  simp only [line,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem jet_action (hL : 3 ≤ L) (r B : ℝ) (x : Named L) (i : Axis)
    (f : Site L → ℝ) (a : Three) (g : Store (Site L) (L^3) → ℝ) :
    (∑ z, addJet (bondField i f) univ (generator L r B) (x,a) z * g z) =
      ∑ e : Event L, rate r B x e *
        ∑ k : Three, jet (draw (oriented i f) e) a k * g (advance x e,k) := by
  rw [Fintype.sum_prod_type]
  simp only [addJet,of_apply,mul_assoc,← mul_sum]
  rw [generator_action r B x (fun y =>
    ∑ k : Three, jet (raw (L^3) (bondField i f) univ x y) a k * g (y,k))]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : rate r B x e = 0
  · rw [he,zero_mul,zero_mul]
  rw [raw_event hL i f _ _ he]

theorem jet_words (hL : 3 ≤ L) (r B : ℝ) (x y : Named L) (i : Axis)
    (f : Site L → ℝ) (a b : Three) (n : ℕ) :
    (addJet (bondField i f) univ (generator L r B) ^ n) (x,a) (y,b) =
      ∑ w : Word L n, if finish x w = y then
        weight r B x w * jet (line (draw (oriented i f)) w) a b else 0 := by
  induction n generalizing x a with
  | zero =>
    have ht (w : Word L 0) : line (draw (oriented i f)) w = 0 := by simp [line]
    by_cases h : x = y <;> simp [ht,Matrix.one_apply,h]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,jet_action hL,sum_words]
    refine sum_congr rfl fun e _ => ?_
    simp only [ih,finish_cons,weight_cons,line_cons,jet_add,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    by_cases he : finish (advance x e) w = y
    · simp only [he,ite_true,Matrix.mul_apply,mul_sum]
      exact sum_congr rfl fun k _ => by ring
    simp [he]

theorem jet_exponential (L : ℕ) (r B h : ℝ) (i : Axis) (f : Site L → ℝ) :
    exp (addJet (bondField i f) univ (generator L r B)) = Real.exp (Mott.offset L B) •
      propagated (bondField i f) (L^3) h B (cubicRates L r) univ := by
  rw [generator_eq, jet_sum, jet_smul, jet_smul, jet_one (bond_diag i f),exp_shift]
  unfold propagated
  rw [drift_cubic,← jet_smul _ _ (-B),← jet_smul _ _ B,smul_neg,neg_smul]

theorem jet_raw (hL : 3 ≤ L) (r B h : ℝ) (i : Axis) (f : Site L → ℝ)
    (x y : Named L) :
    HasSum (fun n => ∑ w : Word L n,
      (if finish x w = y then (n.factorial : ℝ)⁻¹ * weight r B x w else 0) *
      (line (draw (oriented i f)) w : ℝ)^2)
      (Real.exp (Mott.offset L B) * propagated (bondField i f) (L^3) h B (cubicRates L r) univ
        (x,0) (y,2)) := by
  have hs := matrix_series_entry (addJet (bondField i f) univ (generator L r B)) (x,0) (y,2)
  rw [jet_exponential L r B h,Matrix.smul_apply,smul_eq_mul] at hs
  simpa only [smul_eq_mul,jet_words hL,jet_square,ite_mul,mul_ite,mul_zero,zero_mul,
    mul_sum,mul_assoc] using hs

theorem jet_mass (hL : 3 ≤ L) (r B h : ℝ) (i : Axis) (σ : Wiring (L^3))
    (f : Site L → ℝ) (x : Named L) :
    HasSum (fun n => ∑ w : Word L n, mass r B (σ,x,w) * (line (draw (oriented i f)) w : ℝ)^2)
      (propagated (bondField i f) (L^3) h B (cubicRates L r) univ (x,0) (x ∘ σ,2) /
        (Nat.factorial (L^3) * Z L r B)) := by
  have hs := ((jet_raw hL r B h i f x (x ∘ σ)).mul_left (Real.exp (-(Mott.offset L B)))).div_const
    (Nat.factorial (L^3) * Z L r B)
  rw [← mul_assoc (Real.exp _),← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at hs
  simpa only [mass,Mott.raw,div_mul_eq_mul_div,mul_assoc,mul_sum,sum_div] using hs

end Mott.Wind.Full
