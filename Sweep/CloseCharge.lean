module

public import Sweep.CloseSecond

/-! # Conditional arc energy for a family of position-dependent rewards -/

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


variable (G : TestSet α)

def reconnect (P : Finset α) (x : α) (c : Toss ι) :=
  redirect D (swap x (nextPin (D.run c) P x))

def remnant (P : Finset α) (x : α) (c : Toss ι) :=
  mesh ((reconnect D P x c).run c) (P.erase x)

omit [Fintype ι] in
theorem remnant_parts (hx : x ∈ P) (c : Toss ι) :
    remnant D P x c ∪ shard (D.run c) P x = mesh (D.run c) P ∧
    Disjoint (remnant D P x c) (shard (D.run c) P x) :=
  close_parts hx (f := D.run c) rfl

omit [Fintype ι] in
theorem select_exit (hx : x ∈ P) (c : Toss ι) (v : Switches ι α → Finset α → Finset α → ℝ) :
    (∑ y ∈ P,
      let R := redirect D (swap x y)
      let B := mesh (R.run c) (P.erase x)
      flag (x ∉ B) * v R B (loop (R.run c) x)) =
      v (reconnect D P x c) (remnant D P x c) (shard (D.run c) P x) := by
  rw [sum_eq_single_of_mem (nextPin (D.run c) P x) (next_mem _ hx)]
  · dsimp only
    have hv : x ∉ remnant D P x c := (close_iff hx (next_mem (D.run c) hx) (D.run c)).mpr rfl
    unfold remnant reconnect at hv
    rw [show loop ((redirect D (swap x (nextPin (D.run c) P x))).run c) x =
        shard (D.run c) P x from close_loop hx rfl,
      flag_one hv,one_mul]
    rfl
  intro y hy hne
  have he : ¬ x ∉ mesh ((redirect D (swap x y)).run c) (P.erase x) :=
    mt (close_iff hx hy (D.run c)).mp (Ne.symm hne)
  simp only [flag_zero he,zero_mul]

def afterCharge (P : Finset α) (x : α) (c : Toss ι)
    (q : Switches ι α → Finset α → α → ℝ) :=
  let R := reconnect D P x c
  let B := remnant D P x c
  arcPower (R.run c) (P.erase x) (q R B)

def afterEnergy (P : Finset α) (x : α) (c : Toss ι)
    (q : Switches ι α → Finset α → α → ℝ) :=
  let R := reconnect D P x c
  let B := remnant D P x c
  energy R B (P.erase x) (q R B)

theorem after_energy (hb : D.Built) (hx : x ∈ P) (q : Switches ι α → Finset α → α → ℝ) :
    ((fair ι).law.eval fun c => G.score (D.run c) P x * afterCharge D P x c q) ≤
    ((fair ι).law.eval fun c => G.score (D.run c) P x * afterEnergy D P x c q) := by
  let w := fun (_ : Finset α) A => G.mass A
  let W := (fair ι).law
  let F (c : Toss ι) (R : Switches ι α) B A :=
    w B A * arcPower (R.run c) (P.erase x) (q R B)
  let E (_ : Toss ι) (R : Switches ι α) B A :=
    w B A * energy R B (P.erase x) (q R B)
  have h (c : Toss ι) := select_exit D hx c
  change W.eval (fun c => F c (reconnect D P x c) (remnant D P x c) (shard (D.run c) P x)) ≤
    W.eval (fun c => E c (reconnect D P x c) (remnant D P x c) (shard (D.run c) P x))
  simp only [← h,Weighted.eval_sum]
  exact sum_le_sum fun y _ => second_exposed _ (redirect_built D hb (swap x y))
    x (P.erase x) w (fun _ => G.nonneg) (q (redirect D (swap x y)))

theorem charges (hb : D.Built) (hx : x ∈ P)
    (q : (α → ℝ) → Switches ι α → Finset α → α → ℝ) :
    ((fair ι).law.eval fun c => G.score (D.run c) P x *
      G.weigh (fun p => afterCharge D P x c (q p))) ≤
    ((fair ι).law.eval fun c => G.score (D.run c) P x *
      G.weigh (fun p => afterEnergy D P x c (q p))) := by
  simp only [← G.weigh_mul,G.eval_swap]
  exact G.mono fun p => after_energy D G hb hx (q p)

end Mott.Wind.Resolvent
