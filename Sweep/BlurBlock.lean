module

public import Sweep.BlurStream

/-! # Powers of cube averages seen from a uniform site -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


variable {b : ℕ} [NeZero b]



def block (b : ℕ) (f : Root τ L K n m d → ℝ) (x : Root τ L K n m d) :=
  Spatial.smooth b (fun u => f (u,x.2)) x.1

def broad (b : ℕ) (f : Root τ L K n m d → ℝ) := block b (block b (block b f))

omit [DecidableEq τ] [NeZero b] in
theorem broad_eq (b : ℕ) (f : Root τ L K n m d → ℝ) (x : Root τ L K n m d) :
    broad b f x = blur b (fun u => f (u,x.2)) x.1 := rfl

omit [DecidableEq τ] in
theorem block_le {c : ℝ} {f : Root τ L K n m d → ℝ} (ha : ∀ x, |f x| ≤ c)
    (x : Root τ L K n m d) : |block b f x| ≤ c :=
  (unif (Site b)).abs_upper (unif_total _) fun _ _ => ha _

omit [DecidableEq τ] in
theorem broad_le {c : ℝ} {f : Root τ L K n m d → ℝ} (ha : ∀ x, |f x| ≤ c)
    (x : Root τ L K n m d) : |broad b f x| ≤ c :=
  block_le (block_le (block_le ha)) x

omit [DecidableEq τ] [NeZero b] in
theorem block_sub (b : ℕ) (f g : Root τ L K n m d → ℝ) (x : Root τ L K n m d) :
    block b (fun x => f x - g x) x = block b f x - block b g x :=
  (unif (Site b)).eval_sub (fun u => f (x.1 + Spatial.offset L u,x.2)) (fun u => g (x.1 + Spatial.offset L u,x.2))

omit [DecidableEq τ] [NeZero b] in
theorem broad_sub (b : ℕ) (f g : Root τ L K n m d → ℝ) (x : Root τ L K n m d) :
    broad b (fun x => f x - g x) x = broad b f x - broad b g x := by
  simp only [broad,funext (block_sub b f g),funext (block_sub b (block b f) (block b g)),block_sub]

end Mott.Scene
