module

public import Sweep.MarginSize

/-! # A comparison theorem directly for the bond law with uniform routing -/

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


def listen (hr : 0 ≤ r) (hw : 0 ≤ w) (hl : width R ≤ L) (hk : 2 ≤ K)
    (cal : Calendar τ m d) (f : Survey R K n m → ℝ) :=
  (bondLaw L K n m hr hw).eval fun z =>
    meanOn hl hk cal f 0 (pieces (cubicGraph L) z)

include U hv hv' hf in
theorem listen_gap (hr : 0 ≤ r) (hw : 0 ≤ w) (hl : width R ≤ L) (hm : width R ≤ M)
    (hk : 2 ≤ K) (cal : Calendar τ m d) (ha : 5 ≤ a) (hp : m+1 ≤ a) (hd : R ≤ a^6006)
    (hc : reserveCost m (((m+1:ℕ):ℝ)*w) ≤ a) (hu : margin m (((m+1:ℕ):ℝ)*w) ≤ a)
    (hs : a^100000 ≤ L) (hs' : a^100000 ≤ M) :
    |listen hr hw hl hk cal f - listen hr hw hm hk cal f| * (a:ℝ)^1000 ≤ 4 := by
  have hL : 3 ≤ L := by unfold width at hl; omega
  have hM : 3 ≤ M := by unfold width at hm; omega
  have H := cubic_dilute (K := K) (n := n) (m := m) hL hr
    (U.small.trans (strength_le U.upper)) U.lower
  have H' := cubic_dilute (K := K) (n := n) (m := m) hM hr
    (U.small.trans (strength_le U.upper)) U.lower
  obtain ⟨μ,hμ,hz⟩ := H.center hk
  obtain ⟨μ',hμ',hz'⟩ := H'.center hk
  let P := U.law hL (hμ.trans (by norm_num)) n
  let P' := U.law hM (hμ'.trans (by norm_num)) n
  rw [listen,listen,bond_filled P H hr hw,bond_filled P' H' hr hw]
  obtain ⟨_,hg,h₁,h₂⟩ := margin_width ha hd hs
  obtain ⟨_,_,h₃,h₄⟩ := margin_width ha hd hs'
  rw [← elapsed_eq n] at hv hv'
  have he := read_filled (hl := hl) (hm := hm) H H' hμ hμ' hz hz' hf hv hv'
    hk cal hg (by unfold blockSize; positivity) h₁ h₂ h₃ h₄
  rw [elapsed_eq] at he
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (margin_power ha hp hd hc hu)

end Mott.Spatial
