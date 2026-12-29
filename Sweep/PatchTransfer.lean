module

public import Sweep.PatchBag
public import Sweep.ChargeWall

/-! # Invariance of a local test under relabeling an isolated spatial patch -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Patch
set_option synthInstance.maxSize 512

variable {V W Ω Ξ : Type} [DecidableEq V] [DecidableEq W]
    {G : Vicinity V} {H : Vicinity W} {e : V ↪ W} {D A B : Finset V}

variable [Fintype Ω] [Fintype Ξ] [DecidableEq Ω] [DecidableEq Ξ]
    {F : Catalogue V Ω} {J : Catalogue W Ξ} {b : Ω ↪ Ξ}
    {w : Ω → ℝ} {w' : Ξ → ℝ}

namespace Copy
variable (C : Copy F J e b D) (hw : ∀ p, F.supp p ⊆ D → w' (b p) = w p)
include C hw

theorem mass {f : Finset Ω → ℝ} {g : Finset Ξ → ℝ}
    (hf : ∀ A ∈ F.bags D, g (A.map b) = f A) :
    J.massOn w' (D.map e) g = F.massOn w D f := by
  symm
  refine sum_bij (fun A _ => A.map b) (fun _ => (C.holders _).mpr)
    (fun _ _ _ _ h => Finset.map_injective b h) (fun P hP => by
      obtain ⟨A,ha,he⟩ := C.onto hP
      exact ⟨A,ha,he⟩) ?_
  intro A ha
  rw [prod_map,hf A ha]
  exact congrArg (· * f A) (prod_congr rfl fun p hp =>
    (hw p (F.mem_objects.mp ((F.mem_bags.mp ha).1 hp)).1).symm)

theorem partition :
    J.partition w' (D.map e) = F.partition w D := by
  simpa only [Catalogue.massOn_const,mul_one] using C.mass hw
    (f := fun _ => (1:ℝ)) (g := fun _ => (1:ℝ)) (fun _ _ => rfl)

theorem average {f : Finset Ω → ℝ} {g : Finset Ξ → ℝ}
    (hf : ∀ A ∈ F.bags D, g (A.map b) = f A) :
    J.localMean w' (D.map e) g = F.localMean w D f := by
  rw [Catalogue.localMean,Catalogue.localMean,C.mass hw hf,C.partition hw]

theorem portion {Q : Ω → ℤ} {Q' : Ξ → ℤ}
    (hq : ∀ p, Q' (b p) = Q p) (x : V) :
    J.localMean w' (D.map e) (J.atCell Q' (e x)) =
      F.localMean w D (F.atCell Q x) := by
  refine C.average hw (fun A _ => ?_)
  rw [Catalogue.atCell,Catalogue.atCell,sum_map]
  refine sum_congr rfl fun p _ => ?_
  simp only [Catalogue.share,C.support,Finset.mem_map',hq,Catalogue.size,card_map]

end Copy
end Mott.Patch

