module

public import Sweep.BlurMean

/-! # The current entering the resolvent with an explicit zero extension -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 2500000

variable {d₀ b j h C : ℕ} [NeZero b] {i : Axis}


def field (i : Axis) (x : Root τ L K n m d) :=
  if P.regular x.2 then
    stream x.2.book.floorSite (x.2.book.floorStep i) (active x.2) x.1
  else 0

theorem field_size (i : Axis) (x : Root τ L K n m d) : |P.field i x| ≤ P.load x := by
  rw [field,load]
  split
  · exact stream_size (q := x.2.book.floorStep i) x.2.book.floorSite
      (fun z => disp_bound x.2.book i z) (active x.2) x.1
  simp

theorem field_moment (ha : P.access C n) (k : ℕ) (h : Wide a C m w ((k+2)*100000) j)
    (i : Axis) :
    (P.root n).eval (fun x => |P.field i x|^k) ≤ Weighted.tailCap j k 10 :=
  ((P.root n).eval_mono fun x _ => pow_le_pow_left₀ (abs_nonneg _) (P.field_size i x) k).trans
    (P.load_moment ha k h)

theorem field_sq (ha : P.access C n) (h : Wide a C m w 400000 j)
    (i : Axis) :
    (P.root n).eval (fun x => (P.field i x)^2) ≤ Weighted.tailCap j 2 10 := by
  simpa only [sq_abs] using P.field_moment ha 2 h i

theorem field_four (ha : P.access C n) (h : Wide a C m w 600000 j)
    (i : Axis) :
    (P.root n).eval (fun x => (P.field i x)^4) ≤ Weighted.tailCap j 4 10 := by
  simpa only [show 4 = 2*2 by decide,pow_mul,sq_abs] using P.field_moment ha 4 h i

theorem low_nn (R : ℝ) (x : Scene τ L K n m d) : 0 ≤ low R x := by
  rw [low,stream_price]
  exact sum_nonneg fun _ _ => lowPrice_nonneg _ _

theorem physical_power (hb : b ≤ L) {R : ℝ} (hr : R^2 ≤ b)
    (i : Axis) (x : Scene τ L K n m d) :
    (b:ℝ)^2 * (∑ u, broad b (P.field i) (u,x)^2) ≤
      13 * low R x + 2197/b * ∑ u, (P.field i (u,x))^2 := by
  by_cases hx : P.regular x
  · simp only [broad_eq,field,hx,↓reduceIte]
    exact stream_power hb hr _ _ _ _
  have := low_nn R x
  simp only [broad,block,field,hx,↓reduceIte,Spatial.smooth,Weighted.eval_const,zero_mul,
    zero_pow (by decide : 2 ≠ 0),sum_const_zero,mul_zero,add_zero]
  exact mul_nonneg (by norm_num) this

end Mott.Scene.Trial
