module

public import Sweep.SprayAverage
public import Mott.Slice

/-! # Pushing signed probes on real particle labels into the circuit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] [DecidableEq α]

namespace Spray
variable {P Q R B : Finset α} {f : Perm α} {i x : α}

variable {p : ℕ} (Z : Fin p ↪ α) (w : Fin p → ℝ)
  {t K η : ℝ} {σ : Wiring p}

def lift := Function.extend Z w (fun _ => 0)

omit [Fintype α] [DecidableEq α] in
@[simp] theorem lift_at (i : Fin p) : lift Z w (Z i) = w i :=
  Z.injective.extend_apply _ _ _

omit [Fintype α] [DecidableEq α] in
theorem lift_away (hx : x ∉ Set.range Z) : lift Z w x = 0 :=
  Function.extend_apply' _ _ x hx

omit [DecidableEq α] in
theorem lift_sum (F : α → ℝ → ℝ) (hf : ∀ x, F x 0 = 0) :
    ∑ x, F x (lift Z w x) = ∑ i, F (Z i) (w i) := by
  rw [← sum_subset (subset_univ (univ.map Z)) (f := fun x => F x (lift Z w x)) ?_,sum_map]
  · simp only [lift_at]
  intro x _ hx
  rw [lift_away,hf]
  rintro ⟨i,rfl⟩
  exact hx (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

omit [DecidableEq α] in
theorem lift_mul (g : α → ℝ) :
    ∑ x, lift Z w x * g x = ∑ i, w i * g (Z i) :=
  lift_sum Z w (fun x v => v * g x) (fun _ => zero_mul _)

omit [DecidableEq α] in
theorem fits_lift (ht : 0 < t) (hk : 0 ≤ K)
    (hp : ∀ i, t * |w i| ≤ 1) (hb : ∑ i, |w i| ≤ K)
    (ha : 1 ≤ t * η) (hh : η ≤ 1) (hf : P.card ≤ t * η) :
    Fits P (lift Z w) t K η := by
  refine ⟨ht,hk,?_,(lift_sum Z w (fun _ v => |v|) (fun _ => abs_zero)).trans_le hb,
    ha,hh,hf⟩
  intro x
  by_cases hx : x ∈ Set.range Z
  · obtain ⟨i,rfl⟩ := hx; rw [lift_at]; exact hp _
  rw [lift_away _ _ hx,abs_zero,mul_zero]; exact zero_le_one

theorem lift_squares (he : SectionOf f σ Z) :
    squares (group f) (lift Z w) = squares (orbit σ) w := by
  rw [expand,expand,lift_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [lift_mul]
  unfold SectionOf at he
  simp only [group_eq,he,show orbit σ = group σ from rfl]

end Spray
end Mott
