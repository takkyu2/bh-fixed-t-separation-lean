module

public import Sweep.SprayArc

/-! # Closed recursion for the last probe encountered on a cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] [DecidableEq α]

namespace Spray
variable {P Q R B : Finset α} {f : Perm α} {i x : α}

def marks (y : Toss α) := univ.filter fun i => y i = true

omit [DecidableEq α] in
@[simp] theorem marked (y : Toss α) (x : α) : x ∈ marks y ↔ y x = true := by simp [marks]

theorem two (x : α) (y : Toss α) (z : α) :
    z ∈ marks (setBit x true y) ↔ z = x ∨ z ∈ marks (setBit x false y) := by
  by_cases hz : z = x <;> simp [setBit,hz]

variable (D : Spray α)

def beam (f : Perm α) (R B : Finset α) (x : α) :=
  D.law.eval fun y => colour f (marks y) R B x

def reach (f : Perm α) (x : α) :=
  D.law.eval fun y => flag (Live f (marks y) x)

theorem equation (f : Perm α) (R B : Finset α) (x : α) :
    D.beam f R B x - (1-D.p x) * D.beam f R B (f.symm x) =
      D.p x * signAt R B x * D.reach f x := by
  unfold beam reach
  rw [← Weighted.eval_mul,← Weighted.eval_sub,← Weighted.eval_mul,← D.resample x,← D.resample x
    (fun y => D.p x * signAt R B x * flag (Live f (marks y) x))]
  refine D.law.eval_congr fun y _ => ?_
  let P := marks (setBit x false y)
  let Q := marks (setBit x true y)
  have hp : x ∉ P := by simp [P,setBit]
  have hq : x ∈ Q := by simp [Q,setBit]
  have ha : Live f Q x := ⟨x,hq,.rfl⟩
  have hh : colour f P R B (f.symm x) = colour f P R B x := by
    exact congrArg₂ (· - ·) (relay hp f R) (relay hp f B)
  have hk : flag (¬ Live f P x) = 1 - flag (Live f P x) := by
    by_cases h : Live f P x <;> simp [flag,h]
  dsimp only [both]
  rw [read_arc (.start hq),change_pin (f := f) (R := R) (B := B) (two x y) hp,
    hh,flag_one ha,hk]
  ring

end Spray
end Mott
