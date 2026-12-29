module

public import Sweep.WitnessSum

/-! # Remote complements control the expected energy of all selected arcs -/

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




def farPower (f : Perm α) (P : Finset α) (s : α → Site L) (t : ℕ) (q : α → ℝ) :=
  ∑ x ∈ P, flag (reachableFar f P s t x) * flow q (shard f P x)^2

def darkField (η : ℝ) (s : α → Site L) (Q m F : ℕ) (a : Toss ι × Toss α)
    (q : α → ℝ) (x : α) :=
  if darkRoot D η s Q m F a x ∧ flow q (loop (D.run a.1) x) ≠ 0 then q x else 0

omit [NeZero L] [Fintype ι] in
theorem field_same (a : Toss ι × Toss α) (_hx : x ∈ B) (hB : B ⊆ loop (D.run a.1) x)
    (q : α → ℝ) (η : ℝ) (s : α → Site L) (Q m F : ℕ) :
    flow (darkField D η s Q m F a q) B =
      if darkRoot D η s Q m F a x ∧ flow q (loop (D.run a.1) x) ≠ 0 then flow q B else 0 := by
  have hh (y) (hy : y ∈ B) : darkRoot D η s Q m F a y ↔ darkRoot D η s Q m F a x :=
    and_congr_right' <| not_congr ⟨fun h => covers h (mem_loop.mp (hB hy)).symm,
      fun h => covers h (mem_loop.mp (hB hy))⟩
  have he (y) (hy : y ∈ B) : darkField D η s Q m F a q y =
      if darkRoot D η s Q m F a x ∧ flow q (loop (D.run a.1) x) ≠ 0 then q y else 0 := by
    simp only [darkField,hh y hy,← loop_eq (mem_loop.mp (hB hy))]
  rw [flow,sum_congr rfl he]
  split <;> simp [flow, *]

omit [NeZero L] in
theorem far_nn (f : Perm α) (P : Finset α) (s : α → Site L) (t : ℕ) (q : α → ℝ) :
    0 ≤ farPower f P s t q :=
  sum_nonneg fun _ _ => mul_nonneg (flag_nonneg _) (sq_nonneg _)

theorem far_price (hb : D.Built) (hf : Embedded D s q₃)
    (hm : m ≤ t^2) (ht : 1 ≤ t) (hn : window Q L ≤ 2^N)
    (hp : 0 < η) (hu : η ≤ 1/2) (P : Finset α) (q : α → ℝ) (F : ℕ) :
    (blend ι (uniformPins α hp hu)).eval (fun a =>
      farPower (D.run a.1) P s t (darkField D η s Q m F a q)) ≤
      returnFee L Q N t η * (fair ι).law.eval (fun c => arcPower (D.run c) P q) := by
  simp only [farPower,shard_sum,Weighted.eval_sum,mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hh := sum_le_sum (s := univ) fun z _ => ticket_bound D hb hf hm ht hn hp hu hx z q F
  dsimp only at hh
  rw [← Weighted.eval_sum _ _ (fun z a =>
    ticket (D.run a.1) P s t x z q * flag (darkRoot D η s Q m F a x)),
    ← mul_sum,← Weighted.eval_sum _ _ (fun z c => ticket (D.run c) P s t x z q)] at hh
  simp only [← sum_mul,ticket_sum] at hh
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left
    (Weighted.eval_mono _ fun c _ => mul_le_of_le_one_left (sq_nonneg _)
      (by unfold flag; split <;> norm_num)) (returnFee_nonneg L Q N t hp.le)))
  refine Weighted.eval_mono _ fun a _ => ?_
  rw [field_same D a (shard_self _ hx) (fun _ h => mem_loop.mpr (mem_shard.mp h).same)]
  split
  · rename_i h
    rw [flag_one h.1,mul_one]
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero]
  exact mul_nonneg (mul_nonneg (flag_nonneg _) (sq_nonneg _)) (flag_nonneg _)

end Mott.Wind.Resolvent
