module

public import Sweep.ProjectionGrid

/-! # Cost of replacing each endpoint by a spatial average -/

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

set_option exponentiation.threshold 250000000000

variable {d₀ b j C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {x : Scene τ L K n m d}

variable {hd : width R ≤ L} {q : ℕ} {B : ℝ} {f : Spatial.Survey R K n m → ℝ}

open Spatial.Bands

open Weighted
variable {W : Weighted (Spatial.Survey R K n m)} {G : Root τ L K n m d → Prop}
  {hd₁ : width k ≤ L} {hd₂ : width D ≤ L} {F : Root τ L K n m d → ℝ}
  {δ ε : ℝ}


variable {c : ℝ}

omit [DecidableEq τ] in
theorem abs_step (hc : 0 ≤ c) (h : ∀ i, (P.root n).eval (fun x => |north F i x|) ≤ c)
    (hj : separation u 0 ≤ j) :
    (P.root n).eval (fun x => |F (slid u x) - F x|) ≤ j*c := by
  have he : (P.root n).variation (fun v x => F (slid v x)) u 0 ≤ j*c := by
    refine (P.root n).walk_ahead hc ?_ hj
    intro v i _
    refine le_trans ?_ ((P.slide_eval (fun x => |north F i x|) v).trans_le (h i))
    simp only [variation,north,slid,add_assoc]
    rw [show ahead v i = v + ahead 0 i from by rw [← advance_add,add_zero]]
  simpa only [variation,slid,add_zero,Prod.mk.eta] using he

omit [DecidableEq τ] in
theorem end_cost (hc : 0 ≤ c) (h : ∀ i, (P.root n).eval (fun x => |north F i x|) ≤ c)
    (hb : b ≤ L) :
    (P.root n).eval (fun x => |F x - block b F x|) ≤ 3*b*c := by
  let V := unif (Site b)
  have ht : V.total = 1 := unif_total _
  have hh (y : Site b) : (P.root n).eval (fun x => |F (slid (Spatial.offset L y) x) - F x|) ≤
      3*b*c := by
    have he := offset_length hb (0:Site L) y
    rw [zero_add,← sep_symm] at he
    simpa using P.abs_step hc h he
  refine le_trans ?_ (V.eval_upper ht (fun y _ => hh y))
  rw [eval_swap]
  refine eval_mono _ fun x _ => ?_
  refine le_trans ?_ (V.abs_eval _)
  rw [eval_sub,V.const_eval ht,abs_sub_comm]
  exact le_rfl

omit [DecidableEq τ] in
theorem end_pair (h : Panel (P.root n) (record hd) G W) (J : Root τ L K n m d → ℝ) :
    W.variation (P.imageValue G hd F) u v ≤
      W.variation (P.imageValue G hd J) u v + 2 * (P.root n).eval (fun x => |F x-J x|) := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add
    (P.seen_dom h (fun x => F x - J x) u) (P.seen_dom h (fun x => F x - J x) v)))
  rw [variation,variation,seen,seen,← eval_add,← eval_add]
  refine W.eval_mono fun z _ => ?_
  simp only [imageValue,eval_sub]
  generalize (P.partLaw G hd z).eval (fun x => F (slid u x)) = a₁
  generalize (P.partLaw G hd z).eval (fun x => F (slid v x)) = a₂
  generalize (P.partLaw G hd z).eval (fun x => J (slid u x)) = b₁
  generalize (P.partLaw G hd z).eval (fun x => J (slid v x)) = b₂
  rw [abs_sub_comm a₂ b₂]
  linarith only [abs_sub_le a₁ b₁ a₂,abs_sub_le b₁ b₂ a₂]

end Mott.Scene.Trial
