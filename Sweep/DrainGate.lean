module

public import Sweep.DrainScan

/-! # Choosing the comparison component before averaging over internal switches -/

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


def chamber (s : α → Site L) (Q m : ℕ) (P B : Finset α) :=
  let C := corePart D m B
  if ∃ d, mesh (D.run d) P = B ∧ ∃ b, Compare (live D C d) (place s C) b Q then C else ∅

def drainCost (Q : ℕ) (R δ : ℝ) := drainRate Q R + δ * (162 * (Q:ℝ)^3)

theorem drainCost_pos (hR : 0 < R) (hδ : 0 ≤ δ) (Q : ℕ) : 0 ≤ drainCost Q R δ := by
  unfold drainCost drainRate; positivity

theorem chamber_energy (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hq : ∀ i z, |q₃ i z| ≤ 1) (hR : 0 < R) (hl : R ≤ L)
    (j : Axis) (hδ : 0 ≤ δ) (Q m : ℕ) :
    let G := quartModes s q₃ R j hδ
    let C := corePart D m B
    G.weigh (fun p => energy D B P (drain p (chamber D s Q m P B))) ≤
      drainCost Q R δ * (3*#C + chargeMass s q₃ C) := by
  let C := corePart D m B
  have hn := charge_pos s q₃ C
  have ht := drainCost_pos hR hδ Q
  dsimp only [chamber]
  split
  · rename_i hh
    obtain ⟨d,hd,b,hg⟩ := hh
    have hi := core_isolated D hd m
    rw [quart_modes]
    have he := mul_le_mul_of_nonneg_left (drain_one D hb hd hi hg hq j) hδ
    have ha := drain_sum D hb hd hi hg hR hl hq
    unfold drainCost
    linarith only [he,ha,mul_nonneg (mul_nonneg hδ (pow_nonneg (Nat.cast_nonneg (α := ℝ) Q) 3))
      (Nat.cast_nonneg (α := ℝ) #C)]
  have he (q : α → ℝ) : energy D B P (drain q ∅) = 0 := by
    rw [energy_formula D hb hc]; simp [drain]
  simp only [he,TestSet.weigh,Weighted.eval_const,zero_mul]
  exact mul_nonneg ht (add_nonneg (by positivity) hn)

omit [NeZero L] in
theorem chamber_good (hc : mesh (D.run c) P = B) (he : corePart D m B = C)
    {b : Site L → C} (hg : Compare (live D C c) (place s C) b Q) :
    chamber D s Q m P B = C := by
  subst C
  exact ite_eq_left ⟨c,hc,b,hg⟩

omit [NeZero L] in
theorem chamber_empty (s : α → Site L) (Q : ℕ) (P : Finset α) (h : corePart D m B = ∅) :
    chamber D s Q m P B = ∅ := by simp [chamber,h]

omit [Fintype α] [Fintype ι] [NeZero L] in
theorem chamber_count {b : Site L → C} (hg : Compare (live D C c) (place s C) b Q) :
    (L:ℝ)^3 ≤ Q * (#C:ℝ) := by
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,Mott.site_card,Nat.cast_pow,Fintype.card_coe]
    using hg.2.2.1.sum (fun _ => 1) (fun _ => zero_le_one)

end Mott.Wind.Resolvent
