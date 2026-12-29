module

public import Sweep.TwinLimit

/-! # Fourth total-current and second self-winding moments of the physical law -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Twin
set_option synthInstance.maxSize 512

open NormedSpace
open scoped Matrix.Norms.Operator

variable {L K n m : ℕ} {r B t : ℝ}


open Resolvent (bondField bond_diag bondSum)
open Sweep.Current (draw oriented line)

def bits (i : Axis) (C : Pick (L^3)) (e : Event L) :=
  (atomD C.1 i e,atomD C.2 i e)

theorem bits_total (i : Axis) (C : Pick (L^3)) (w : Word L n) :
    along (bits i C) w = ((turn w i C.1:ℝ),(turn w i C.2:ℝ)) := by
  induction n with
  | zero => simp [along,turn,seamHops,Prod.mk_zero_zero]
  | succ n ih =>
    obtain ⟨⟨e,w⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Event L)).surjective w
    change along _ (Fin.cons e w) = (_, _)
    simp only [Fin.consEquiv_apply,along_cons,ih,turn_cons,bits]
    rfl

theorem self_square (hL : 3 ≤ L) (r B : ℝ) (i : Axis) :
    HasSum (fun n => ∑ a : History L n, mass r B a * selfTerm i a ^ 2)
      (expectation L false (seam i) r B) := by
  refine exact_reading false _ (seam_diag i) (bits i) ?_ (fun a => selfTerm i a ^ 2) ?_
  · intro _ C _ x e he
    exact Prod.ext (raw_event hL _ _ _ _ he) (raw_event hL _ _ _ _ he)
  intro n a
  simp only [picks,groups,Bool.false_eq_true,↓reduceIte,loops_cycles,
    sum_product,bits_total,meter_read,selfTerm]
  rw [sq (∑ C ∈ cycles a.1, (turn a.2.2 i C:ℝ)^2),sum_mul_sum]

theorem total_square (hL : 3 ≤ L) (r B : ℝ) (i : Axis) (f : Site L → ℝ) :
    HasSum (fun n => ∑ a : History L n,
      mass r B a * (line (draw (oriented i f)) a.2.2 ^ 2)^2)
      (expectation L true (bondField i f) r B) := by
  let q := draw (oriented i f)
  let u := fun _ : Pick (L^3) => fun e => (q e,q e)
  refine exact_reading true _ (bond_diag i f) u ?_ (fun a => (line q a.2.2 ^ 2)^2) ?_
  · intro _ C hC x e he
    simp only [picks,groups,↓reduceIte,singleton_product_singleton,mem_singleton] at hC
    subst C
    simp only [inputs,u,Full.raw_event hL i f x e he,q]
  intro n a
  simp only [picks,groups,↓reduceIte,singleton_product_singleton,sum_singleton,
    meter_read,along,Prod.fst_sum,Prod.snd_sum,u,line]
  ring

theorem reading_total (hp : L^3 ≤ K) (n m : ℕ)
    {w : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) (i : Axis) (f : Site L → ℝ) :
    reading true (bondField i f) hp n m hr hw =
      (Full.bondLaw L K n m hr hw).eval fun z => (bondSum hp z i f ^ 2)^2 := by
  rw [reading_eq]
  simp only [stat_true,bondSum,Resolvent.flow,Weighted.const_eval _ (spool_total hp _)]

end Mott.Wind.Twin
