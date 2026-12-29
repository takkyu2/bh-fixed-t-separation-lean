module

public import Sweep.FarFlow
public import Mott.Brief

/-! # Probability of a distant first hit with the complete circuit exposed -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}



open Cylinder

namespace Stack
variable {B₀ B₁ : Stack ι (Fin m) p N M H} {e : Perm (Port p N M)}
  {A₀ : Fin m → Point → Prop} {ε δ : ℝ} {V : Finset Node} {j : Fin m}


variable [Fintype ι] [NeZero m] {r : ℕ}
  (h : Duplex B₀ B₁ e ℓ A₀ C S ε P) (hf : B₀.Passage ℓ A₀)
  (hd : B₀.Different ℓ A₀)
  (hb : Bands ℓ k r) (hi : m ≤ ℓ.b^k) (hn : 8*(r+1) ≤ n)

include h hf hd hb hi hn

theorem Duplex.remote
    (hz : z ∈ P) (hv : v ∈ P) (he : ∀ j, z ∉ (B₀.atlas j).largePins ℓ (A₀ j))
    (hx : ℓ.clear4 k n (Cylinder.pad A₀) (B₀.homeAt z))
    (hy : ¬Near (radius ℓ k n) (B₀.homeAt z) (B₀.homeAt v))
    (hr : 0 < r) (hδ : 0 ≤ δ) (hq : ℓ.cost*2 ≤ r*δ^2) :
    (fair ι).law.event (fun c => nextPin (B₀.machine.run c) P z = v) ≤
      δ + ℓ.noise k n (ε^3) := by
  have hs : ε^3 ≤ 1/2 := (pow_le_pow_left₀ h.costs.positive.le h.costs.small 3).trans (by norm_num)
  have ht := Layout.noise4 (h.rare hd) hs hb.height
    (hi.trans (Nat.pow_le_pow_right ℓ.base_pos hb.height)) hx
  let F := B₀.atlas (B₀.tag z.2)
  change (fair ι).law.event (fun c => nextPin (F.machine.run c) P z = v) ≤ _
  rw [F.stream_mean hz hv]
  refine le_trans ?_ (add_le_add_right ht δ)
  rw [← (fair ι).law.const_eval (fair ι).total δ,Weighted.event_flag,← Weighted.eval_add]
  refine Weighted.eval_mono _ fun c _ => ?_
  change _ ≤ δ + flag (B₀.Bad ℓ A₀ P k n z c)
  by_cases he' : B₀.Bad ℓ A₀ P k n z c
  · rw [flag_one he']
    exact ((F.stream hz c).in_unit v).2.trans (le_add_of_nonneg_left hδ)
  rw [flag_zero he',add_zero]
  by_contra! hh
  have hp := hδ.trans_lt hh
  have hu := (remote_flow (F.stream hz c) h.guard hf hb hi hn (h.cuts z hz) he hx hy he' hp
    (stream_path (F := F) hp)).trans hq
  exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hh hδ (by decide : 2 ≠ 0))
    (Nat.cast_pos.mpr hr : 0 < (r:ℝ))).not_ge hu

theorem Duplex.brief
    (hz : z.1.2 = 0) (hv : v.1.2 = 0)
    (hx : ℓ.clear4 k n (Cylinder.pad A₀) (B₀.homeAt z))
    (hy : ¬Near (radius ℓ k n) (B₀.homeAt z) (B₀.homeAt v))
    (hr : 0 < r) (hδ : 0 ≤ δ) (hq : ℓ.cost*2 ≤ r*δ^2) (t : ℕ) :
    (fair ι).law.event (fun c => Short (B₀.machine.run c) t z v ∧
      z ∉ shadow (B₀.machine.run c) t P) ≤ δ + ℓ.noise k n (ε^3) := by
  have hne : z ≠ v := by rintro rfl; exact hy (Near.refl _ _)
  by_cases he : z ∈ P
  · rw [event_none (fun c h => h.2 (shadow_now he _ _))]
    exact add_nonneg hδ (ℓ.noise_nonneg _ _ (pow_nonneg h.costs.positive.le _))
  let R := insert z (insert v P)
  have hP : P ⊆ R := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  have ho : OnCuts R := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact hz
    rcases mem_insert.mp hu with rfl|hu
    · exact hv
    exact h.cuts _ hu
  refine (Weighted.event_mono _ ?_).trans ((h.larger hP ho).remote hf hd hb hi hn
    (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
    (fun j hh => he (h.guard.fixed j hh)) hx hy hr hδ hq)
  exact fun _ _ hs => hs.1.pin hne hs.2

end Stack
end Atlas
end Mott
