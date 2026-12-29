module

public import Sweep.MacroModel
public import Sweep.BalanceSum

/-! # Bounding the moment lost to small winding or imperfect cancellation -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel

variable {i : Axis} {h : History L n} {A : Finset (Label L)} {d ρ q : ℝ}

def largeKept (d ρ q : ℝ) (i : Axis) (h : History L n) :=
  if balanced d i h then macroPart ρ q i h else 0

def largeEvent (d ρ q : ℝ) (i : Axis) (h : History L n) :=
  if balanced d i h ∧ ∃ A ∈ cycles h.1, selected ρ q i h A then (1:ℝ) else 0

theorem macro_bounds (ρ q : ℝ) (i : Axis) (h : History L n) :
    0 ≤ macroPart ρ q i h ∧ macroPart ρ q i h ≤ energy i h :=
  ⟨sum_nonneg fun _ _ => by split <;> positivity,
    sum_le_sum fun _ _ => by split <;> simp [sq_nonneg]⟩

theorem largeKept_bounds (d ρ q : ℝ) (i : Axis) (h : History L n) :
    0 ≤ largeKept d ρ q i h ∧ largeKept d ρ q i h ≤ energy i h := by
  unfold largeKept
  split
  · exact macro_bounds _ _ _ _
  exact ⟨le_rfl,energy_nn _ _⟩

theorem remove_small (hl : 0 < L) (hq : 0 ≤ q) (ρ : ℝ) (i : Axis) (h : History L n) :
    macroPart ρ 0 i h ≤ macroPart ρ (q*ρ) i h + q := by
  let V : ℝ := ((L^3:ℕ):ℝ)
  have hv : 0 < V := by unfold V; positivity
  have hm : (∑ A ∈ cycles h.1, q * A.card / V) = q := by
    rw [← sum_div,← mul_sum]
    have hs := Mott.Wind.sum_cycles (N := L^3) h.1 (fun _ => (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at hs
    change (∑ A ∈ cycles h.1, (A.card:ℝ)) = V at hs
    rw [hs,mul_div_cancel_right₀ _ hv.ne']
  calc
    _ ≤ macroPart ρ (q*ρ) i h + ∑ A ∈ cycles h.1, q * A.card / V := by
      rw [macroPart,macroPart,← sum_add_distrib]
      refine sum_le_sum fun A _ => ?_
      by_cases he : selected ρ 0 i h A
      · rw [ite_eq_left he]
        split
        · exact le_add_of_nonneg_right (by positivity)
        next hn =>
          rw [zero_add]
          have ht : (WC h.2.2 i A:ℝ)^2 < q*ρ := lt_of_not_ge fun ht => hn ⟨he.1,ht⟩
          exact ht.le.trans (by
            rw [le_div_iff₀ hv,mul_assoc]
            exact mul_le_mul_of_nonneg_left he.1 hq)
      rw [ite_eq_right he]
      split <;> positivity
    _ = _ := by rw [hm]

theorem largeKept_split (hl : 0 < L) (hq : 0 ≤ q) (d ρ : ℝ) (i : Axis) (h : History L n) :
    macroPart ρ 0 i h ≤ largeKept d ρ (q*ρ) i h + (energy i h - kept d i h) + q := by
  unfold largeKept kept
  split
  · rw [sub_self,add_zero]
    exact remove_small hl hq _ _ _
  rw [zero_add,sub_zero]
  exact (macro_bounds _ _ _ _).2.trans (le_add_of_nonneg_right hq)

theorem largeKept_le (hl : 0 < L) (hd : 0 ≤ d) (ρ q : ℝ) (i : Axis) (h : History L n) :
    largeKept d ρ q i h ≤ cap d L * largeEvent d ρ q i h := by
  by_cases he : ∃ A ∈ cycles h.1, selected ρ q i h A
  · refine le_trans ?_ (show kept d i h ≤ cap d L * largeEvent d ρ q i h from by
      simpa only [largeEvent,he,and_true,chosen] using kept_le hl hd i h)
    unfold largeKept kept
    split
    · exact (macro_bounds _ _ _ _).2
    exact le_rfl
  have hz : macroPart ρ q i h = 0 :=
    sum_eq_zero fun A hA => ite_eq_right fun hx => he ⟨A,hA,hx⟩
  simp [largeKept,hz,largeEvent,he]

end Kernel
end Sweep

