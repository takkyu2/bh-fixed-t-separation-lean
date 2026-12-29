module

public import Sweep.MarginMean

/-! # A power error for arbitrary bounded signed observations -/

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


include U in
theorem listen_scaled (hr : 0 ≤ r) (hw : 0 ≤ w) (hl : width R ≤ L)
    (hk : 2 ≤ K) (cal : Calendar τ m d) {b : ℝ} (hf : ∀ a, |f a| ≤ b) :
    listen hr hw hl hk cal f = 2*b*listen hr hw hl hk cal (fun a => scaled b (f a)) - b := by
  have hL : 3 ≤ L := by unfold width at hl; omega
  rw [← watch_mean U hr hw hl hk cal f 0,← watch_mean U hr hw hl hk cal _ 0,
    ← Weighted.eval_mul]
  have he := audience_total U hr hw hL K n
  conv_rhs => rhs; rw [← Weighted.const_eval _ he b]
  rw [← Weighted.eval_sub]
  exact Weighted.eval_congr _ fun _ _ => (scaled_eq (hf _)).symm

include U hv hv' in
theorem listen_signed (hr : 0 ≤ r) (hw : 0 ≤ w) (hl : width R ≤ L) (hm : width R ≤ M)
    (hk : 2 ≤ K) (cal : Calendar τ m d) (ha : 5 ≤ a) (hp : m+1 ≤ a) (hd : R ≤ a^6006)
    (hc : reserveCost m (((m+1:ℕ):ℝ)*w) ≤ a) (hu : margin m (((m+1:ℕ):ℝ)*w) ≤ a)
    (hs : a^100000 ≤ L) (hs' : a^100000 ≤ M) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ z, |f z| ≤ b) :
    |listen hr hw hl hk cal f - listen hr hw hm hk cal f| * (a:ℝ)^1000 ≤ 8*b := by
  rw [listen_scaled U hr hw hl hk cal hf,listen_scaled U hr hw hm hk cal hf,
    sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*b),mul_assoc]
  have hh := listen_gap (f := fun z => scaled b (f z)) U hv hv' (fun _ => scaled_unit _ _)
    hr hw hl hm hk cal ha hp hd hc hu hs hs'
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*b)).trans_eq (by ring)

end Mott.Spatial
