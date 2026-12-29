module

public import Sweep.SilentArc

/-! # A return bound charged once per exposed history -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {ι α : Type} [DecidableEq ι] [Fintype ι]
  {D : Switches ι α} {c : Toss ι} {Y : Survey α} {P : Finset α} {z v w : α}

variable [DecidableEq α] [Fintype α] {δ : ℝ}

theorem return_test (hb : D.Built) (hy : Y.starts = {z})
    (E : Toss ι → Prop) (hf : ∀ c, E c → ¬Live (D.run c) P z) (hd : 0 ≤ δ)
    (h : ∀ c, E c → (Y.current (D := D) hb (show Y.starts ⊆ insert z P by
      rw [hy]; exact singleton_subset_iff.mpr (mem_insert_self _ _)) c).inflow z ≤ δ) :
    (fair ι).law.event E ≤ δ := by
  let Q := insert z P
  let H := D.expose Q (Y.asked D)
  let F := fun c => flag (E c)
  rw [Weighted.event_flag,← (fair ι).tower H]
  apply Weighted.eval_upper _ (fair ι).total
  intro c _
  by_cases hs : ∃ y, H y = H c ∧ E y
  swap
  · refine le_trans (b := 0) ?_ hd
    apply Weighted.eval_upper _ ((fair ι).total_given _ _)
    intro y hy
    exact (flag_zero (fun he => hs ⟨y,((fair ι).law.mem_given H |>.mp hy).2,he⟩)).le
  obtain ⟨y,he,ht⟩ := hs
  rw [← (fair ι).law.given_eq H he]
  refine le_trans ?_ (h y ht)
  change _ ≤ ((fair ι).law.given H y).eval fun c => received (D.run c) Q Y.starts z
  apply Weighted.eval_mono
  intro u _
  rw [received_pin (show z ∈ Q from mem_insert_self _ _),hy,mem_singleton,Equiv.symm_apply_eq]
  apply flag_mono
  intro hu
  have hz := hf u hu
  have hd : Disjoint ({z} : Finset α) P := disjoint_singleton_left.mpr fun hp => hz ⟨z,hp,.rfl⟩
  have hv := (avoids_iff (f := D.run u) hd).mp
    (fun _ h => mem_singleton.mp h ▸ hz) z (mem_singleton_self _)
  rw [singleton_union,mem_singleton] at hv
  exact hv.symm

end Mott

