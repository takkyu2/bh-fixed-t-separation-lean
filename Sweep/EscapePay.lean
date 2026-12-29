module

public import Sweep.EscapeGood

/-! # A remote endpoint on a wholly unmarked cycle pays a return probability -/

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




theorem dark_charged (hb : D.Built) (hf : Embedded D s q₃)
    (hd : t^2 + 1 ≤ separation (s z) (s x)) (hm : m ≤ t^2) (ht : 1 ≤ t)
    (hn : window Q L ≤ 2^N) (hp : 0 < η) (hu : η ≤ 1/2)
    (a : Toss ι × Toss α) (ha : ¬unsafeSample D η s Q m F a)
    (hx : x ∉ kept D a) (hz : z ∈ loop (D.run a.1) x) :
    charged (redirect D (swap x z)) (uniformPins α hp hu) x z (returnFee L Q N t η) a := by
  let P := insert z (marks a.2)
  let H := redirect D (swap x z)
  have hxz : x ≠ z := by
    intro h
    rw [h,sep_self] at hd
    omega
  have hxp : x ∉ P := fun h => (mem_insert.mp h).elim hxz fun he => hx (marked _ _ he)
  have he := dark_target hx hz
  have hc := (close_iff (mem_insert_self x P)
    (mem_insert_of_mem (mem_insert_self z (marks a.2))) (D.run a.1)).mpr he
  rw [erase_insert hxp] at hc
  have hz' : z ∉ kept H a := by
    change z ∉ mesh (swap x z * D.run a.1) (marks a.2)
    rw [dark_close hx hz]
    exact fun h => hx (covers h (mem_loop.mp hz).symm)
  refine ⟨hc,hz',gap_trace D _ hf hb hd hm ht hn (fun _ => rfl) hp hu (covers_all _ _ _)
    (c := a.1) (P := P) rfl hc (marked _ _ (mem_insert_self _ _)) ?_⟩
  have hh := safe_open D a ha (P := insert x P)
    (fun u h => mem_insert_of_mem (mem_insert_of_mem h)) x (mem_insert_self _ _)
  dsimp only [remnant,reconnect] at hh
  rw [show nextPin (D.run a.1) (insert x P) x = z from he,erase_insert hxp] at hh
  exact hh

theorem dark_pay (hb : D.Built) (hf : Embedded D s q₃)
    (hd : t^2 + 1 ≤ separation (s z) (s x)) (hm : m ≤ t^2) (ht : 1 ≤ t)
    (hn : window Q L ≤ 2^N) (hp : 0 < η) (hu : η ≤ 1/2)
    {w : Toss ι → ℝ} (ha : sees (redirect D (swap x z)) x w)
    (hw : ∀ c, 0 ≤ w c) (F : ℕ) :
    (blend ι (uniformPins α hp hu)).eval (fun a => w a.1 *
      flag (¬unsafeSample D η s Q m F a ∧ x ∉ kept D a ∧ z ∈ loop (D.run a.1) x)) ≤
      returnFee L Q N t η * (fair ι).law.eval w := by
  refine le_trans ?_ (charge_bound _ (uniformPins α hp hu) (redirect_built D hb _)
    (covers_all _ _ _) (returnFee_nonneg L Q N t hp.le) ha hw z)
  refine Weighted.eval_mono _ fun a _ => mul_le_mul_of_nonneg_left ?_ (hw _)
  by_cases he : ¬unsafeSample D η s Q m F a ∧ x ∉ kept D a ∧ z ∈ loop (D.run a.1) x
  · rw [flag_one he,flag_one (dark_charged D hb hf hd hm ht hn hp hu a he.1 he.2.1 he.2.2)]
  rw [flag_zero he]; exact flag_nonneg _

end Mott.Wind.Resolvent
