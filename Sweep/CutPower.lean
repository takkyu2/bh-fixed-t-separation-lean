module

public import Sweep.CutReward

/-! # Single-rate bounds after exact erasure of all waiting steps -/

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


variable {r : ℝ} {T : Finset α} {L : ℕ} [NeZero L] {p : α → ℝ}

def uniformPins (α : Type) (hp : 0 < r) (hu : r ≤ 1/2) : Spray α :=
  ⟨fun _ => r,fun _ => ⟨hp.le,by linarith⟩⟩

omit [Fintype ι] in
theorem covers_all (hp : 0 < r) (hu : r ≤ 1/2) : Covers D (uniformPins α hp hu) := by
  refine ⟨?_,fun x => show r < 1 by linarith⟩
  intro c C hC
  obtain ⟨x,_,rfl⟩ := mem_image.mp hC
  exact ⟨x,mem_inter.mpr ⟨own _ _,mem_filter.mpr ⟨mem_univ _,hp⟩⟩⟩

def cutCost (L : ℕ) (hb : D.Built) (ha : Active D T)
    (hp : 0 < r) (hu : r ≤ 1/2) (q : α → ℝ) :=
  geometricCost (compressed D hb ha) (uniformPins T hp hu) r L (datum T q)

theorem cut_power (hb : D.Built) (ha : Active D T) (hp : 0 < r) (hu : r ≤ 1/2)
    (hl : 2 ≤ L) (hf : Lifted D q p L) (ht : ∀ c z, z ∉ T → p (D.run c z) = p z)
    (hq : ∀ z ∉ T, q z = 0) :
    (fair ι).law.eval (fun c => self q (D.run c)) ≤
      (#T * r + 1) * (4 * flow q univ ^ 2 + 3 * cutCost D L hb ha hp hu q) := by
  have hh := self_geometry (compressed D hb ha) _ (covers_all _ hp hu)
    (compressed_built D hb ha) (fun z => rfl) hp hu hl
    (compressed_lift D hb ha hf ht)
  rw [reduced_flow hq] at hh
  have he : overhead (uniformPins T hp hu) = #T * r + 1 := by
    simp only [overhead,uniformPins,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  rw [he] at hh
  exact le_trans (le_of_eq (Weighted.eval_congr _ fun c _ =>
    (reduced_self (D.run c) hq).symm)) hh

end Mott.Wind.Resolvent
