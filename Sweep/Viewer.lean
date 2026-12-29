module

public import Sweep.AlbumPart

/-! # Sampling a common record and then a template in the first torus -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


open Patch Weighted
set_option exponentiation.threshold 250000000000
variable {P : Trial cal s r w a L K} {Q : Trial cal s r w a M K}
  {R j k t b l : ℕ} {i : Axis} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d} {u v : Site L}

variable {W : Weighted (Spatial.Survey R K n m)}


abbrev SampleAt (τ : Type) (L K n m d R : ℕ) [NeZero K] [NeZero L] [Fintype τ] :=
  Spatial.Survey R K n m × Root τ L K n m d

structure Viewer (P : Trial cal s r w a L K) (W : Weighted (Spatial.Survey R K n m)) (j t : ℕ) where
  hd : width R ≤ L
  panel : Panel (P.root n) (record hd) (P.clearAt j t) W

namespace Viewer
variable (A : Viewer P W j t) (B : Viewer Q W j t)
  {z : Spatial.Survey R K n m} {l₀ : SampleAt τ L K n m d R}

def samples := P.partLaw (n:=n) (P.clearAt j t) A.hd
def pairs := W.joint A.samples

theorem unit_mass (hz : z ∈ W.dom) : (A.samples z).total = 1 := A.panel.normal hz

theorem includes (hx : l₀ ∈ A.pairs.dom) :
    l₀.1 ∈ W.dom ∧ P.clearAt j t l₀.2 ∧ record A.hd l₀.2 = l₀.1 := by
  obtain ⟨hz,hy⟩ := W.mem_joint.mp hx
  exact ⟨hz,(section_mem.mp hy).2⟩

theorem comparable (hr : j+t^8000+5 ≤ R) (hx : l₀ ∈ A.pairs.dom)
    (hy : y ∈ (B.samples l₀.1).dom) :
    P.companions Q A.hd B.hd j t l₀.2 y :=
  ⟨(A.includes hx).2.1,(section_mem.mp hy).2.1,
    (A.includes hx).2.2.trans (section_mem.mp hy).2.2.symm,hr⟩

theorem recover (g : Spatial.Survey R K n m → ℝ) :
    A.pairs.eval (fun z => g z.1) = W.eval g :=
  first_eval (V:=A.samples) (fun _ hz => A.unit_mass hz) g

theorem bounded : A.pairs.total ≤ 1 := by
  have he := A.recover (fun _ => 1)
  simp only [eval_const,one_mul] at he
  exact he.trans_le (A.panel.total_le.trans_eq (P.normal _))

end Viewer

end Mott.Scene.Trial
