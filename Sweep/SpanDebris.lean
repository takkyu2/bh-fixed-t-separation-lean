module

public import Sweep.SpanSmall

/-! # Discarding small components and taking a union over nearby sites -/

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
variable {B : Book τ L K n m (L^3) d} {π : Reel (L^3) n m}
open Spray Wind.Scale


variable {j k : ℕ} {u : Site L}

open Patch
variable {C p h : ℕ}


theorem debris_price (hp : P.paid n) :
    (P.root n).event P.debris ≤ 2*(Sweep.FilmEnergy.marks L:ℝ)^3/(L:ℝ)^3 := by
  have h := P.hi.mass
  have he := h.side
  have ht := h.one
  have hb : (1:ℝ) / (L:ℝ)^12 ≤ (Sweep.FilmEnergy.marks L:ℝ)^3/(L:ℝ)^3 :=
    (div_le_div_of_nonneg_right (one_le_pow₀ ht) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ he (by decide)))
  refine (P.debris_le hp).trans ((add_le_add (show _ ≤ (Sweep.FilmEnergy.marks L:ℝ)^3/(L:ℝ)^3 from ?_) hb).trans_eq (by ring))
  rw [P.hi.density,Window.coarse,← mul_div_assoc,← mul_div_assoc,pow_succ (Sweep.FilmEnergy.marks L:ℝ) 2,pow_two]
  rw [← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul h.bound h.small (by positivity) (by positivity))
      (by positivity)) (by positivity)

theorem debris_simple (hp : P.paid n) :
    (P.root n).event P.debris ≤ 2/(L:ℝ)^2 := by
  have h := P.hi.mass
  have hx := h.side
  have hw := (pow_le_pow_right₀ h.one (by decide : 3 ≤ 2400)).trans h.space
  refine (P.debris_price hp).trans ?_
  rw [pow_succ (L:ℝ) 2,← div_div,div_le_iff₀ (by positivity),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by gcongr) (by positivity)

omit [DecidableEq τ] in
theorem off_distance (x y : Site L) : separation 0 (y-x) = separation x y := by
  unfold separation
  refine sum_congr rfl fun i _ => ?_
  change ringSep ((0:Site L) i) ((y-x) i) = ringSep (x i) (y i)
  rw [Circle.dist_difference,Circle.dist_difference (x i)]
  simp only [Pi.zero_apply,Pi.sub_apply,zero_sub,neg_sub]

omit [DecidableEq τ] in
theorem close_event (hw : width j ≤ L) (f : Root τ L K n m d → Prop) :
    (P.root n).event (fun x => ∃ y, separation x.1 y ≤ j ∧ f (y,x.2)) ≤
      (width j:ℝ)^3 * (P.root n).event f := by
  let T := Tags.ball (0:Site L) j
  let g := fun v (x : Root τ L K n m d) => f (x.1+v,x.2)
  refine ((P.root n).event_union T g ?_).trans ?_
  · rintro x _ ⟨y,hy,hf⟩
    refine ⟨y-x.1,Tags.mem_ball.mpr ((off_distance _ _).trans_le hy),?_⟩
    simpa only [g,add_sub_cancel] using hf
  have hv (v : Site L) : (P.root n).event (g v) = (P.root n).event f := P.shifted (fun x => flag (f x)) v
  simp only [hv,sum_const,nsmul_eq_mul]
  rw [← Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (packed_sites hw _))
    (Weighted.event_nonneg _ _)

end Mott.Scene.Trial
