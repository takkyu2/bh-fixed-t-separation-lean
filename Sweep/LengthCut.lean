module

public import Sweep.LengthRamp
public import Winding.Lift

/-! # Converting fractional cuts of a cycle to physical particle fractions -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open PD3 MeasureTheory

namespace Length
variable {a b c x θ ε : ℝ} {k : ℕ} {φ ψ : ℝ → ℝ}

def gate (a x : ℝ) : ℝ := if a < x then 1 else 0

theorem evaluate_gate (σ : Perm L) (k : ℕ) [NeZero L] :
    evaluate σ (gate ((k:ℝ)/((L^3:ℕ):ℝ))) = fraction k σ := by
  let f := fun j : Label L => if k < (orbit σ j).card then (1:ℝ) else 0
  have h (C : Finset (Label L)) (hc : C ∈ cycles σ) :
      ∑ j ∈ C, f j = C.card * gate ((k:ℝ)/((L^3:ℕ):ℝ)) (part C) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun j hj => ?_
    have hj' : orbit σ j = C := by
      obtain ⟨y,_,rfl⟩ := mem_image.mp hc
      exact Mott.orbit_const hj
    dsimp only [f,gate,part]
    have : 0 < L := NeZero.pos _
    simp only [hj',div_lt_div_iff_of_pos_right (by positivity : 0 < ((L^3:ℕ):ℝ)),Nat.cast_lt]
  change _ = (∑ j, f j) / ((L^3:ℕ):ℝ)
  have hh : (∑ j, f j) = ∑ C ∈ cycles σ, ∑ j ∈ C, f j :=
    (Mott.Wind.sum_cycles σ f).symm
  rw [hh,sum_congr rfl h,sum_div,evaluate]
  exact sum_congr rfl fun C _ => by rw [part,div_mul_eq_mul_div]

theorem cut_eq (v g : ℝ) (k L : ℕ) [NeZero L] :
    probe v g (gate ((k:ℝ)/((L^3:ℕ):ℝ))) L = tail v g k L := by
  simp only [probe,evaluate_gate]; rfl

theorem lower (hv : 0 ≤ v) (hg : 0 ≤ g) (hab : a < b) (h : c ≤ a) (L : ℕ) :
    probe v g (ramp a b) L ≤ probe v g (gate c) L := by
  refine probe_mono hv hg (fun x _ => ?_) _
  unfold gate
  split
  · exact (ramp_unit ..).2
  next h' => exact (below hab ((le_of_not_gt h').trans h)).le

theorem upper (hv : 0 ≤ v) (hg : 0 ≤ g) (hab : a < b) (h : b ≤ c) (L : ℕ) :
    probe v g (gate c) L ≤ probe v g (ramp a b) L := by
  refine probe_mono hv hg (fun x _ => ?_) _
  unfold gate
  split
  next h' => exact (above hab (h.trans h'.le)).ge
  exact (ramp_unit ..).1

end Length

end Sweep
