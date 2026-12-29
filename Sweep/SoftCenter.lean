module

public import Sweep.SoftUnique

/-! # Separating the mean drift at a single rate on a transversal -/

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


open Spray

variable (S : Spray α)

def average (q : α → ℝ) (B : Finset α) := flow q B / flow S.p B

def centered (q : α → ℝ) (B : Finset α) (z : α) := q z - average S q B * S.p z

theorem mean_mul (ht : transversal f (positiveSet S)) (hc : mesh f P = B) (q : α → ℝ) :
    average S q B * flow S.p B = flow q B := by
  by_cases h : B.Nonempty
  · obtain ⟨z,hz⟩ := h
    obtain ⟨x,hx⟩ := ht _ (listed f z)
    obtain ⟨hx,hp⟩ := mem_inter.mp hx
    have hm := covers (hc.symm ▸ hz : z ∈ mesh f P) (mem_loop.mp hx)
    rw [hc] at hm
    have hv : 0 < flow S.p B :=
      sum_pos' (fun a _ => (S.bounds a).1) ⟨x,hm,(mem_filter.mp hp).2⟩
    exact div_mul_cancel₀ _ hv.ne'
  simp [not_nonempty_iff_eq_empty.mp h,flow]

theorem flow_centered (ht : transversal f (positiveSet S)) (hc : mesh f P = B) (q : α → ℝ) :
    flow (centered S q B) B = 0 := by
  simp only [flow,centered,sum_sub_distrib,← mul_sum]
  exact sub_eq_zero.mpr (mean_mul S ht hc q).symm

theorem centered_energy (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    {r : ℝ} (hr : ∀ z, S.p z = 0 ∨ S.p z = r) (q : α → ℝ) :
    kernelEnergy D S B q =
      kernelEnergy D S B (centered S q B) + (2-r) * average S q B * flow q B := by
  let t := average S q B
  let u := incoming D S B q
  have he (z : α) : leak S z * ((u z)^2 - (u z - t)^2) =
      (2-r) * t * (2 * (S.p z * u z) - t * S.p z) := by
    unfold leak
    rcases hr z with h|h <;> rw [h] <;> ring
  have ha : (∑ z ∈ B, leak S z * u z ^ 2) - ∑ z ∈ B, leak S z * (u z - t) ^ 2 =
      (2-r) * t * flow q B := by
    rw [← sum_sub_distrib]
    simp only [← mul_sub,he]
    rw [← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum]
    rw [current_conservation D S hs hb hc q]
    change (2-r)*t*(2 * flow q B - t * flow S.p B) = _
    rw [show t * flow S.p B = flow q B from mean_mul S (hs.1 c) hc q]
    ring
  have hi (z : α) (hz : z ∈ B) :
      incoming D S B (centered S q B) z = u z - t := incoming_shift D S hs hb hc q t hz
  rw [energy_identity D S hs hb hc,energy_identity D S hs hb hc,
    show (2-r) * average S q B * flow q B = _ from ha.symm,add_assoc]
  have hl : (∑ z ∈ B, leak S z * incoming D S B (centered S q B) z ^ 2) =
      ∑ z ∈ B, leak S z * (u z - t) ^ 2 :=
    sum_congr rfl fun z hz => by rw [hi z hz]
  rw [hl,add_sub_cancel]
  refine congrArg (· + _) (sum_congr rfl fun z hz => ?_)
  rw [stepDiff,stepDiff,hi _ ((closed hc z).mpr hz),hi z hz]
  dsimp only [centered,u,t]; ring

end Mott.Wind.Resolvent
