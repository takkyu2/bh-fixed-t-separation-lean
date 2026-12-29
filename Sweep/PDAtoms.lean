module

public import Sweep.PDRows
public import Sweep.Model

/-! # A cycle contributes a single atom regardless of its length -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

open PD3 MeasureTheory
variable {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ} {k r : ℕ}

/-- One atom per cycle, placed at its smallest label. -/
def representative (σ : Perm L) (i : Label L) := ∀ j ∈ orbit σ i, i ≤ j

def atom (σ : Perm L) (j : ℕ) : ℝ :=
  if h : j < L^3 then
    if representative σ ⟨j,h⟩ then ((orbit σ ⟨j,h⟩).card : ℝ) / (L^3 : ℕ) else 0
  else 0

def ranked (σ : Perm L) := PD3.descending (atom σ)

theorem representatives (σ : Perm L) (F : Finset (Label L) → ℝ) :
    ∑ i with representative σ i, F (orbit σ i) = ∑ C ∈ cycles σ, F C := by
  refine sum_bij (fun i _ => orbit σ i) (fun i _ => mem_image_of_mem _ (mem_univ i))
    ?_ ?_ (fun i _ => rfl)
  · intro i hi j hj he
    apply le_antisymm
    · exact (mem_filter.mp hi).2 j (he.symm ▸ (show j ∈ orbit σ j from Mott.orbit_self ..))
    exact (mem_filter.mp hj).2 i (he ▸ (show i ∈ orbit σ i from Mott.orbit_self ..))
  intro C hc
  obtain ⟨z,_,rfl⟩ := mem_image.mp hc
  have hz : (orbit σ z).Nonempty := ⟨z,Mott.orbit_self ..⟩
  let i := (orbit σ z).min' hz
  have he : orbit σ i = orbit σ z := Mott.orbit_const (min'_mem _ hz)
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
  rw [representative,he]
  exact fun j hj => min'_le _ _ hj

theorem atom_nonneg (σ : Perm L) (j : ℕ) : 0 ≤ atom σ j := by
  unfold atom
  split_ifs <;> positivity

theorem atom_sum (σ : Perm L) (F : ℝ → ℝ) (h0 : F 0 = 0) :
    HasSum (fun i => F (atom σ i)) (∑ C ∈ cycles σ, F ((C.card:ℝ)/(L^3:ℕ))) := by
  have hs : ∑ j ∈ range (L^3), F (atom σ j) =
      ∑ C ∈ cycles σ, F ((C.card:ℝ)/(L^3:ℕ)) := by
    rw [← representatives σ (fun C => F ((C.card:ℝ)/(L^3:ℕ))),sum_filter,sum_fin_eq_sum_range]
    refine sum_congr rfl fun j hj => ?_
    have ht := mem_range.mp hj
    simp only [atom,dite_eq_left ht]
    split <;> simp only [h0]
  rw [← hs]
  exact hasSum_sum_of_ne_finset_zero fun j hj => by simp [atom,mt mem_range.mpr hj,h0]

theorem ranked_power (σ : Perm L) (hk : 0 < k) :
    HasSum (fun i => ranked σ i ^ k) (∑ C ∈ cycles σ, ((C.card:ℝ)/(L^3:ℕ))^k) := by
  have hs : Summable (atom σ) := (atom_sum σ id rfl).summable
  have h0 : (0:ℝ)^k = 0 := zero_pow hk.ne'
  exact (descending_hasSum hs (atom_nonneg σ) (fun x => x^k) h0 _).mpr
    (atom_sum σ _ h0)

theorem ranked_mass (σ : Perm L) [NeZero L] : HasSum (ranked σ) 1 := by
  have h : (∑ C ∈ cycles σ, (C.card:ℝ)/(L^3:ℕ)) = 1 := Mott.Marks.row_mass σ
  simpa only [pow_one,h] using ranked_power σ (k := 1) (by decide)

theorem ranked_prefix (σ : Perm L) (k : ℕ) : ∑ i ∈ range k, ranked σ i ≤ 1 := by
  by_cases h : L = 0
  · subst L
    have hs := ranked_power σ (k := 1) (by decide)
    have hh : HasSum (ranked σ) 0 := by simpa [cycles] using hs
    exact (hh.summable.sum_le_tsum _ (fun _ _ => descending_nonneg ..)).trans
      (hh.tsum_eq.trans_le zero_le_one)
  have : NeZero L := ⟨h⟩
  exact ((ranked_mass σ).summable.sum_le_tsum _ (fun _ _ => descending_nonneg ..)).trans_eq
    (ranked_mass σ).tsum_eq

end Sweep
