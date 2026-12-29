module

public import Sweep.OffDiagonal
public import Sweep.SquareMass

/-! # Variance identities under the physical permutation law -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


def avg (v g : ℝ) (f : Perm L → ℝ) := ∑ σ, law v g σ * f σ
def scatter (v g : ℝ) (f : Perm L → ℝ) := avg v g (fun σ => (f σ - avg v g f)^2)

theorem avg_sub (f h : Perm L → ℝ) :
    avg v g (fun σ => f σ - h σ) = avg v g f - avg v g h := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_add (f h : Perm L → ℝ) :
    avg v g (fun σ => f σ + h σ) = avg v g f + avg v g h := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_scale (a : ℝ) (f : Perm L → ℝ) :
    avg v g (fun σ => a * f σ) = a * avg v g f := by
  simp only [avg,mul_sum,mul_left_comm a]

variable (hv : 0 ≤ v) (hg : 0 ≤ g)
include hv hg

theorem avg_mono {f h : Perm L → ℝ} (he : ∀ σ, f σ ≤ h σ) : avg v g f ≤ avg v g h :=
  sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (he σ) (law_nonneg hv hg _)

theorem avg_const (a : ℝ) (L : ℕ) : avg v g (fun _ : Perm L => a) = a := by
  rw [avg,← sum_mul,law_total L hv hg,one_mul]

theorem scatter_nonneg (f : Perm L → ℝ) : 0 ≤ scatter v g f :=
  sum_nonneg fun σ _ => mul_nonneg (law_nonneg hv hg σ) (sq_nonneg _)

theorem center_eq (f : Perm L → ℝ) (t : ℝ) :
    avg v g (fun σ => (f σ - t)^2) = avg v g (fun σ => f σ ^ 2) - 2*t*avg v g f + t^2 := by
  simp_rw [show ∀ a : ℝ, (a-t)^2 = a^2 - 2*t*a + t^2 from fun _ => by ring]
  rw [avg_add,avg_sub,avg_scale,avg_const hv hg]

theorem scatter_eq (f : Perm L → ℝ) :
    scatter v g f = avg v g (fun σ => f σ ^ 2) - (avg v g f)^2 := by
  rw [scatter,center_eq hv hg]; ring

theorem center_scatter (f : Perm L → ℝ) (t : ℝ) :
    avg v g (fun σ => (f σ - t)^2) = scatter v g f + (avg v g f - t)^2 := by
  rw [center_eq hv hg,scatter_eq hv hg]; ring

theorem scatter_sub (f h : Perm L → ℝ) :
    scatter v g (fun σ => f σ - h σ) ≤ 2 * scatter v g f + 2 * scatter v g h := by
  unfold scatter
  rw [avg_sub,← avg_scale,← avg_scale,← avg_add]
  refine avg_mono hv hg (fun σ => ?_)
  nlinarith only [sq_nonneg ((f σ - avg v g f) + (h σ - avg v g h))]

end Sweep

