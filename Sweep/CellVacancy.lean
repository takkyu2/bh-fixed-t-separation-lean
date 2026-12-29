module

public import Sweep.Canopy
public import Mott.Vacancy

/-! # Mean loss of the common spatial window at fixed exchange time -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


open BoxGrid Cylinder
namespace Atlas.Layout

variable {Ω : Type} {H l j k m L : ℕ} {ℓ : Layout H} {x y : Point}
variable {P : Weighted Ω} {D θ : ℝ} {test : Ω → Fin m → Point → Prop}

def rooted (ℓ : Layout H) (A : Node → Prop) (k : ℕ) (X : Point) :=
  Cylinder.chain ℓ.b ℓ.d ℓ.o A k (0,X)

def defect (ℓ : Layout H) (A : Node → Prop) (k : ℕ) :=
  (ℓ.group k).eval fun X => flag (¬intact ℓ.b A k (0,X))

def vacancy4 (ℓ : Layout H) (A : Node → Prop) (k : ℕ) :=
  (ℓ.group k).eval fun X => flag (¬ℓ.rooted A k X)

theorem vacancy4_step [NeZero L] (hz : ℓ.zoned L) (hk : k < ℓ.d) (A : Node → Prop) :
    ℓ.vacancy4 A k ≤ ℓ.defect A k + ℓ.vacancy4 A (k+1) := by
  rw [vacancy4,defect,vacancy4,← hz.parent_eval hk.le,← hz.parent_eval hk.le,
    ← hz.parent_eval hk,← Weighted.eval_add]
  refine (ℓ.whole L).eval_mono fun s _ => ?_
  have he : parent (ℓ.sideAt (k+1)) (coords s) = parent ℓ.b (parent (ℓ.sideAt k) (coords s)) := by
    rw [sideAt,sideAt,pow_succ,← Nat.mul_assoc,parent_mul]
  rw [he]
  by_cases ht : ℓ.rooted A k (parent (ℓ.sideAt k) (coords s))
  · rw [flag_zero (not_not.mpr ht)]
    exact add_nonneg (flag_nonneg _) (flag_nonneg _)
  rw [flag_one ht]
  rcases fallen_step (test := fun _ : Unit => A) ℓ.base_pos hk () ht with h|h
  · exact le_add_of_le_of_nonneg (flag_one h).symm.le (flag_nonneg _)
  exact le_add_of_nonneg_of_le (flag_nonneg _) (flag_one h).symm.le

theorem vacancy4_top (hw : m ≤ ℓ.b^ℓ.n) (h : Scarcity ℓ.b ℓ.n 1 P (fun ω => Cylinder.pad (test ω)) D θ) :
    P.eval (fun ω => ℓ.vacancy4 (Cylinder.pad (test ω)) ℓ.n) ≤ upperLoss ℓ.b ℓ.d ℓ.n D θ := by
  simp only [vacancy4,group,Weighted.push_eval]
  rw [P.eval_swap]
  refine (unif _).eval_upper (unif_total _) fun i _ => ?_
  refine le_trans ?_ (h.roof ℓ.d ℓ.o)
  rw [Weighted.event_flag]
  exact P.eval_mono fun ω _ => flag_mono fun hx ht =>
    hx (ht.chain ℓ.base_pos hw le_rfl ℓ.height (ℓ.root_mem ℓ.n i))

variable (hp : P.total = 1) (h : ∀ r, Scarcity ℓ.b ℓ.n r P (fun ω => Cylinder.pad (test ω)) D θ)
include hp h

theorem defect_mean (hk : k ≤ ℓ.n) :
    P.eval (fun ω => ℓ.defect (Cylinder.pad (test ω)) k) ≤ ℓ.tax D + 2*θ^(2^k) := by
  have hb := ℓ.base_pos
  have hs := (h 1).scale
  have he := average_at_zero hp h hk (ℓ.nodes k)
  rw [nodes,tiles_card,Nat.cast_pow] at he
  have hm : 0 < ((ℓ.b^(ℓ.d-k):ℕ):ℝ)^3 := by positivity
  simp only [defect,group_eval,P.eval_div]
  refine (div_le_div_of_nonneg_right he hm.le).trans ?_
  rw [add_div, mul_right_comm (2:ℝ) _ (θ^(2^k)),mul_div_cancel_right₀ _ hm.ne']
  exact add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr
      (Nat.pow_le_pow_right hb (Nat.sub_le_sub_left hk _))) _)) _

variable (hw : m ≤ ℓ.b^ℓ.n)
include hw

theorem vacancy4_chain [NeZero L] (hz : ℓ.zoned L) (ht : θ ≤ 1/2) (hk : k ≤ ℓ.n) :
    P.eval (fun ω => ℓ.vacancy4 (Cylinder.pad (test ω)) k) ≤
      upperLoss ℓ.b ℓ.d ℓ.n D θ + ((ℓ.n-k:ℕ):ℝ)*ℓ.tax D + 4*θ^(2^k) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero]
    exact (vacancy4_top hw (h 1)).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (pow_nonneg (h 1).rate _)))
  | of_succ k hk ih =>
    have hs := P.eval_mono fun ω _ => vacancy4_step hz (hk.trans_le ℓ.height) (Cylinder.pad (test ω))
    rw [P.eval_add] at hs
    refine hs.trans ((add_le_add (defect_mean hp h hk.le) ih).trans ?_)
    rw [show ℓ.n-k = ℓ.n-(k+1)+1 by omega,Nat.cast_add,Nat.cast_one]
    linarith only [spike (h 1).rate ht k]

theorem vacancy4_mean [NeZero L] (hz : ℓ.zoned L) (ht : θ ≤ 1/2) (hk : k ≤ ℓ.n) :
    P.eval (fun ω => ℓ.vacancy4 (Cylinder.pad (test ω)) k) ≤ ℓ.risk k D θ := by
  refine (vacancy4_chain hp h hw hz ht hk).trans
    (add_le_add_left (add_le_add_right ?_ _) _)
  have hs := (h 1).scale
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
    (by unfold tax; positivity)

end Atlas.Layout
end Mott

