module

public import Sweep.MarginLaw

/-! # Stationarity and signed tests on the actual film and seed space -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags Book Catalogue
variable {R J L M K n m d : ℕ} [NeZero L] [NeZero M] [NeZero K] {τ : Type}
  {hl : width R ≤ L} {hm : width R ≤ M} {hk : 2 ≤ K} {cal : Calendar τ m d}
  {f : Survey R K n m → ℝ} {u : Site L} {h h' r t : ℝ}

open Bands
variable {a : ℕ} {β : ℝ}
set_option exponentiation.threshold 200000

open Wind Wind.Full
variable {s w : ℝ} (U : MeshSize s r w m)
  (hv : largeEnough m (((m+1:ℕ):ℝ) * w) (rootVol L))
  (hv' : largeEnough m (((m+1:ℕ):ℝ) * w) (rootVol M))
  (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1)


def audience (hr : 0 ≤ r) (hw : 0 ≤ w) :=
  (bondLaw L K n m hr hw).paired (unif (Noise L K n m))

def watch (hl : width R ≤ L) (hk : 2 ≤ K) (cal : Calendar τ m d) (f : Survey R K n m → ℝ)
    (u : Site L) (z : Film (Site L) K n m × Noise L K n m) :=
  observe hl hk cal f u (pieces (cubicGraph L) z.1,z.2)

include U in
omit [NeZero L] in
theorem audience_total (hr : 0 ≤ r) (hw : 0 ≤ w) (hL : 3 ≤ L) (K n : ℕ) [NeZero K] :
    (audience (L := L) (K := K) (n := n) (m := m) hr hw).total = 1 := by
  have H := cubic_dilute (K := K) (n := n) (m := m) hL hr
    (U.small.trans (strength_le U.upper)) U.lower
  let P := U.law hL (show |(0:ℝ)| ≤ 3/8 by norm_num) n
  have he := bond_filled P H hr hw (fun _ => 1)
  rw [Weighted.eval_const,Weighted.eval_const,filled_total,one_mul,one_mul] at he
  exact Weighted.paired_total _ he (unif_total _)

include U in
theorem watch_mean (hr : 0 ≤ r) (hw : 0 ≤ w) (hl : width R ≤ L)
    (hk : 2 ≤ K) (cal : Calendar τ m d) (f : Survey R K n m → ℝ) (u : Site L) :
    (audience hr hw).eval (watch hl hk cal f u) = listen hr hw hl hk cal f := by
  have hL : 3 ≤ L := by unfold width at hl; omega
  have H := cubic_dilute (K := K) (n := n) (m := m) hL hr
    (U.small.trans (strength_le U.upper)) U.lower
  let P := U.law hL (show |(0:ℝ)| ≤ 3/8 by norm_num) n
  rw [audience,Weighted.paired_eval]
  change (bondLaw L K n m hr hw).eval (fun z => meanOn hl hk cal f u (pieces (cubicGraph L) z)) = _
  rw [listen,bond_filled P H hr hw,bond_filled P H hr hw]
  have he := filled_origin H hl hk cal f 0 u
  rw [Weighted.paired_eval,Weighted.paired_eval] at he
  exact he

end Mott.Spatial
