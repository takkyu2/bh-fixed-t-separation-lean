module

public import Sweep.WitnessChoose

/-! # The first suitable endpoint pays the trace estimate only once -/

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




def ticket (f : Perm α) (P : Finset α) (s : α → Site L) (t : ℕ)
    (x z : α) (q : α → ℝ) :=
  flag (chosenFar f P s t x z) * flow q (shard f P x)^2

omit [NeZero L] in
theorem ticket_nn (f : Perm α) (P : Finset α) (s : α → Site L) (t : ℕ)
    (x z : α) (q : α → ℝ) : 0 ≤ ticket f P s t x z q :=
  mul_nonneg (flag_nonneg _) (sq_nonneg _)

omit [NeZero L] [Fintype ι] in
theorem ticket_sees (hx : x ∈ P) (s : α → Site L) (t : ℕ) (z : α) (q : α → ℝ) :
    sees (redirect D (swap x z)) x (fun c => ticket (D.run c) P s t x z q) := by
  intro c d he
  dsimp only [ticket]
  by_cases h : chosenFar (D.run c) P s t x z
  · obtain ⟨hd,hs⟩ := chosen_transfer (g := D.run d) hx h he
    rw [flag_one h,flag_one hd,hs]
  have hv : loop ((redirect D (swap x z)).run c) x = loop ((redirect D (swap x z)).run d) x :=
    loop_same he
  have hd : ¬chosenFar (D.run d) P s t x z :=
    fun hh => h (chosen_transfer (g := D.run c) hx hh fun u hu => (he u (hv.symm ▸ hu)).symm).1
  rw [flag_zero h,flag_zero hd,zero_mul,zero_mul]

omit [NeZero L] in
theorem ticket_sum (f : Perm α) (P : Finset α) (s : α → Site L) (t : ℕ)
    (x : α) (q : α → ℝ) :
    (∑ z, ticket f P s t x z q) =
      flag (reachableFar f P s t x) * flow q (shard f P x)^2 := by
  let V := targets f P s t x
  let z := nextPin f (insert x V) x
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · have hv : chosenFar f P s t x z ↔ reachableFar f P s t x := by
      refine ⟨fun h => mem_mesh.mpr ⟨z,h.1,(mem_loop.mp (chosen_mem h).1).symm⟩,
        fun h => ⟨next_mem_pins h,rfl⟩⟩
    rw [ticket,hv]
  intro y _ hn
  rw [ticket,flag_zero (fun h => hn h.2.symm),zero_mul]

def darkRoot (η : ℝ) (s : α → Site L) (Q m F : ℕ) (a : Toss ι × Toss α) (x : α) :=
  ¬unsafeSample D η s Q m F a ∧ x ∉ kept D a

theorem ticket_bound (hb : D.Built) (hf : Embedded D s q₃)
    (hm : m ≤ t^2) (ht : 1 ≤ t) (hn : window Q L ≤ 2^N)
    (hp : 0 < η) (hu : η ≤ 1/2) (hx : x ∈ P) (z : α) (q : α → ℝ) (F : ℕ) :
    let w := fun c => ticket (D.run c) P s t x z q
    (blend ι (uniformPins α hp hu)).eval (fun a => w a.1 * flag (darkRoot D η s Q m F a x)) ≤
      returnFee L Q N t η * (fair ι).law.eval w := by
  intro w
  by_cases hd : t^2 + 1 ≤ separation (s z) (s x)
  · refine le_trans ?_ (dark_pay D hb hf hd hm ht hn hp hu
      (ticket_sees D hx s t z q) (fun _ => ticket_nn _ _ _ _ _ _ _) F)
    refine Weighted.eval_mono _ fun a _ => le_of_eq ?_
    by_cases h : chosenFar (D.run a.1) P s t x z
    · simp only [w,darkRoot,(chosen_mem h).1,and_true]
    simp only [w,ticket,flag_zero h,zero_mul]
  have he (c) : w c = 0 := by
    unfold w ticket
    rw [flag_zero (fun h => hd (chosen_mem h).2.2),zero_mul]
  simp only [show w = fun _ => 0 from funext he,zero_mul,Weighted.eval_const,mul_zero,le_refl]

end Mott.Wind.Resolvent
