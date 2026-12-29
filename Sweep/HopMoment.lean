module

public import Sweep.TagSeries
public import Sweep.Extension

/-! # A volume-free exponential bound for the number of hops of a given cycle length -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {b c C : ℝ} {i k : Label L} {w u : Label L → ℝ}
  {σ τ : Perm L} {K : Matrix (Site L) (Site L) ℝ}

def price (v g : ℝ) := 2*(v*g) + 6*amplified v

def tagTerm (m : ℕ) (i : Label L) (h : History L n) :=
  if (orbit h.1 i).card = m then Real.exp (3 * activity (orbit h.1 i) h.2.2) else 0

def tagSum (v g : ℝ) (m : ℕ) (i : Label L) :=
  (∑ σ : Perm L, if (orbit σ i).card = m then sewn (v*g)
      (changed v (amplified v) (orbit σ i)) σ else 0) / ((L^3).factorial * Z L v g)

theorem tagSum_le (m : ℕ) (i : Label L) (hv : 0 ≤ v) (hg : 0 ≤ g) :
    tagSum v g m i ≤ Real.exp (price v g * m) := by
  have h := full_bound m i (mul_nonneg hv hg) hv (show 0 ≤ amplified v by unfold amplified; positivity)
  have ht : (∑ σ, sewn (v*g) (fun _ : Label L => v) σ) = (L^3).factorial * Z L v g := by
    simp only [uniform_sewn,Z]
    exact (mul_div_cancel₀ _ (by positivity : ((L^3).factorial : ℝ) ≠ 0)).symm
  rw [ht] at h
  exact (div_le_iff₀ (mul_pos (by positivity) (Z_pos L hv hg))).mpr h

theorem tag_series (v g : ℝ) (m : ℕ) (i : Label L) :
    HasSum (block v g (fun _ => tagTerm m i)) (tagSum v g m i) := by
  rw [tagSum,sum_div]
  unfold block
  simp only [History,Fintype.sum_prod_type]
  apply hasSum_sum
  intro σ _
  by_cases h : (orbit σ i).card = m
  · simpa only [tagTerm,ite_eq_left h] using counted_mass v g (orbit σ i) σ
  simp [tagTerm,h]

def marked (v g : ℝ) (i : Label L) (h : History L n) :=
  Real.exp (3*activity (orbit h.1 i) h.2.2 - price v g * (orbit h.1 i).card)

def boundTag (v g : ℝ) (i : Label L) :=
  ∑ m ∈ range (L^3+1), tagSum v g m i / Real.exp (price v g*m)

theorem marked_series (v g : ℝ) (i : Label L) :
    HasSum (block v g (fun _ => marked v g i)) (boundTag v g i) := by
  have ht := hasSum_sum (s := range (L^3+1))
    (fun m _ => (tag_series v g m i).div_const (Real.exp (price v g * m)))
  unfold boundTag
  convert ht using 1
  funext n
  simp only [block,sum_div]
  rw [sum_comm (s := range _)]
  refine sum_congr rfl fun h _ => ?_
  have hm : (orbit h.1 i).card ∈ range (L^3+1) := mem_range.mpr (Nat.lt_succ_of_le
    ((card_le_univ _).trans_eq (Fintype.card_fin _)))
  rw [sum_eq_single_of_mem _ hm]
  · simp [tagTerm,marked,Real.exp_sub,mul_div_assoc]
  intro m _ hne
  simp [tagTerm,Ne.symm hne]

theorem boundTag_le (i : Label L) (hv : 0 ≤ v) (hg : 0 ≤ g) :
    boundTag v g i ≤ ((L^3 : ℕ):ℝ) + 1 := by
  refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) fun m _ =>
    (div_le_one (Real.exp_pos _)).mpr (tagSum_le m i hv hg)) ?_
  simp

end Kernel
end Sweep
