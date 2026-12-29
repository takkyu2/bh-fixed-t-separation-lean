module

public import Sweep.TouchExterior

/-! # Contact fluctuations summed over all rows before choosing any coarse test arc -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet




def touchZone (s : α → Site L) (Q m : ℕ) (P : Finset α) (c : Toss ι) (x : α) :=
  chamber (reconnect D P x c) s Q m (P.erase x) (remnant D P x c)

def touchFlow (s : α → Site L) (Q m : ℕ) (P : Finset α) (c : Toss ι) (x y : α) :=
  flow (drain (meets D (shard (D.run c) P x)) (touchZone D s Q m P c x)) (shard (D.run c) P y)

def touchNoise (s : α → Site L) (Q m : ℕ) (P : Finset α) (c : Toss ι) :=
  ∑ x ∈ P, ∑ y ∈ P.erase x, touchFlow D s Q m P c x y ^ 2

omit [NeZero L] in
theorem touchNoise_pos (s : α → Site L) (Q m : ℕ) (P : Finset α) (c : Toss ι) :
    0 ≤ touchNoise D s Q m P c :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem touch_row (hb : D.Built) (s : α → Site L) (Q m : ℕ) (hx : x ∈ P) :
    ((fair ι).law.eval fun c => ∑ y ∈ P.erase x, touchFlow D s Q m P c x y ^ 2) ≤
    ((fair ι).law.eval fun c => gapCost L Q * #(shard (D.run c) P x)) := by
  let q := fun (R : Switches ι α) B A => drain (meets D A) (chamber R s Q m (P.erase x) B)
  have he (c : Toss ι) : (∑ y ∈ P.erase x, touchFlow D s Q m P c x y ^ 2) =
      remainderCost D P x c q := by
    unfold remainderCost
    dsimp only
    rw [shard_sum]
    refine sum_congr rfl fun y hy => ?_
    have hh : shard ((reconnect D P x c).run c) (P.erase x) y =
        shard (D.run c) P y := close_rest hx rfl hy
    rw [hh]; rfl
  simp_rw [he]
  refine (exterior_cost D hb hx q).trans (Weighted.eval_mono _ fun c _ => ?_)
  exact touch_energy _ (redirect_built D hb (swap x (nextPin (D.run c) P x)))
    (c := c) (P := P.erase x) rfl _ hb s Q m

theorem touch_noise (hb : D.Built) (s : α → Site L) (Q m : ℕ) (P : Finset α) :
    ((fair ι).law.eval (touchNoise D s Q m P)) ≤ gapCost L Q * Fintype.card α := by
  have he := sum_le_sum (s := P) fun _ hx => touch_row D hb s Q m hx
  unfold touchNoise
  rw [Weighted.eval_sum]
  refine he.trans ?_
  rw [← Weighted.eval_sum]
  refine Weighted.eval_upper _ (fair ι).total fun c _ => ?_
  rw [← mul_sum,shard_all (f := D.run c) (P := P) rfl]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ _) (by unfold gapCost; positivity)

end Mott.Wind.Resolvent
