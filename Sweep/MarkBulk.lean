module

public import Sweep.MarkHigh

/-! # Smoothing the centered renewal energy in the torus frequencies -/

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

def bulkRate (Q : ℕ) (R : ℝ) := 160 * (Q:ℝ)^3 * 32008 / R

theorem bulk_axis (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    {b : Site L → B} (hg : Compare (live D B c) (place s B) b Q) (hR : 0 < R)
    (hl : R ≤ L) (q : α → ℝ) :
    ((L^3:ℕ):ℝ)⁻¹ * (∑ k ∈ low L R, Sweep.Current.green k * ∑ e,
      kernelEnergy D S B (centered S (modeR s q k e) B)) ≤
      bulkRate Q R * Sweep.Chain.budget (place s B) (fun x => q x) := by
  let u := fun x : B => (q x : ℂ)
  let F := fun k => Sweep.Chain.budget (place s B) (waveCharge (place s B) u k)
  have he (k) :
      (∑ e, kernelEnergy D S B (centered S (modeR s q k e) B)) ≤
        160 * (Q:ℝ)^3 * F k := by
    have ht (e) := polar_energy D S hs hb hc hr hp hu hg (modeR s q k e)
      (waveCharge (place s B) u k) e (fun _ => rfl)
    rw [Fintype.sum_bool]
    unfold F
    linarith only [ht true,ht false]
  have hm := sum_le_sum (s := low L R) fun k _ =>
    mul_le_mul_of_nonneg_left (he k) (green_pos k).le
  simp_rw [mul_left_comm (Sweep.Current.green _) (160 * (Q:ℝ)^3),← mul_sum] at hm
  have hw := hm.trans (mul_le_mul_of_nonneg_left (wave_budget (place s B) u hR hl)
    (by positivity))
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ ((L^3:ℕ):ℝ)⁻¹)).trans_eq ?_
  have hv : 0 < ((L^3:ℕ):ℝ) := by have := NeZero.pos L; positivity
  unfold bulkRate u
  field_simp

theorem bulk_sum (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    {b : Site L → B} (hg : Compare (live D B c) (place s B) b Q) (hR : 0 < R)
    (hl : R ≤ L) (hf : Embedded D s q₃) :
    tested R s q₃ (fun q => kernelEnergy D S B (centered S q B)) ≤
      bulkRate Q R * (3 * #B + chargeMass s q₃ B) := by
  have hh (i) := ((live_cubic D hf B c).2 i).budget_bound (live_markov D hb hc) (place s B)
  have he := sum_le_sum (s := univ) fun i _ =>
    (bulk_axis D S hs hb hc hr hp hu hg hR hl (q₃ i)).trans
      (mul_le_mul_of_nonneg_left (hh i) (by unfold bulkRate; positivity))
  rw [← mul_sum _ _ (bulkRate Q R),sum_add_distrib,sum_const,card_univ,show Fintype.card Axis = 3 from Fintype.card_fin 3,
    nsmul_eq_mul,Nat.cast_ofNat,Fintype.card_coe] at he
  exact he

end Mott.Wind.Resolvent
