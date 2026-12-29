module

public import Sweep.Vigil

/-! # Nearest-neighbor motion across a regular boundary after compressing the clock -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


namespace Book
variable [NeZero K] (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {l : Fin (m+1)}
  {i j : B.Mark} {π : Reel p n m} {t u : Stamp n m} {x y : Site L}
  {s : Port p n m} {a : Fin p}

variable [NeZero p] (hc : B.Framed h)


variable {Q : Site L → Prop} (ha : B.Aligned π)
  (hq : B.Vigil h b Q) (c : Toss B.Mark)

include hc

theorem vigil_flip (b : Fin (k+1)) (x : τ) (a : Fin p) (hq : B.Vigil h b Q)
    (hn : ¬(Q (B.localAddr h π b a) ↔
      Q (B.localAddr h π b ((B.panel ha.follows).stepAt c (b,x) a)))) :
    B.BlockSite h b (B.localAddr h π b ((B.panel ha.follows).stepAt c (b,x) a)) ∧
      B.localAddr h π b ((B.panel ha.follows).stepAt c (b,x) a) ∈
        (cubicGraph L).hood (B.localAddr h π b a) := by
  let D := B.panel ha.follows
  obtain ⟨i,hi⟩ := D.flip_move c ((b,x),a) (fun he => hn (by
    rw [← D.step_apply] at he
    rw [show (B.panel ha.follows).stepAt c (b,x) a = a from congrArg Prod.snd he]))
  rcases hi with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hg : B.group i = b := (congrArg (fun u => u.1.1) h₁).symm
    have hl : a = B.source π i := congrArg Prod.snd h₁
    have hr : (B.panel ha.follows).stepAt c (b,x) a = B.sink π i := congrArg Prod.snd h₂
    rw [hr,hl] at hn ⊢
    exact (B.vigil_contact h hc ha hq hg hn).2
  have hg : B.group i = b := (congrArg (fun u => u.1.1) h₁).symm
  have hr : a = B.sink π i := congrArg Prod.snd h₁
  have hl : (B.panel ha.follows).stepAt c (b,x) a = B.source π i := congrArg Prod.snd h₂
  rw [hl,hr] at hn ⊢
  have he := B.vigil_contact h hc ha hq hg (mt Iff.symm hn)
  exact ⟨he.1,(cubicGraph L).flip he.2.2⟩

def station (π : Reel p n m) (u : Fin ((k+1)*p)) :=
  B.localAddr h π (Lane.view u).1 (Lane.view u).2

omit hc [NeZero p] in
@[simp] theorem station_join (π : Reel p n m) (b : Fin (k+1)) (a : Fin p) :
    B.station h π (Lane.join b a) = B.localAddr h π b a := by simp [station]

variable [DecidableEq τ] (α : Stamp N M ≃ τ)

omit hc in
theorem drive (z : Stamp N M) (b : Fin (k+1)) (a : Fin p) :
    (Lane.vehicle (B.panel ha.follows) α c (turn π) (z,Lane.join b a)).2 =
      seamOnly N M (Lane.next k (turn π)) z.1 z.2
        (Lane.join b ((B.panel ha.follows).stepAt c (b,α z) a)) := by
  let D := Lane.level (B.panel ha.follows) α
  change (dial (seamOnly N M (Lane.next k (turn π))) (D.flip c (z,Lane.join b a))).2 = _
  rw [← D.step_apply,Lane.level_step,dial_apply]

theorem vigil_drive (z : Stamp N M) (a : Fin p) (hq : B.Vigil h b Q)
    (hn : ¬(Q (B.localAddr h π b a) ↔ Q (B.station h π
      (Lane.vehicle (B.panel ha.follows) α c (turn π) (z,Lane.join b a)).2))) :
    B.station h π (Lane.vehicle (B.panel ha.follows) α c (turn π) (z,Lane.join b a)).2 ∈
      (cubicGraph L).hood (B.localAddr h π b a) := by
  rw [B.drive ha c α,seamOnly] at hn ⊢
  split
  next he =>
    rw [ite_eq_left he,Lane.next_apply,station_join,B.vigil_seam h hc ha hq] at hn
    obtain ⟨hs,he'⟩ := B.vigil_flip h hc ha c b _ a hq hn
    rw [Lane.next_apply,station_join,B.carry_regular h hc ha hs]
    exact he'
  next he =>
    rw [ite_eq_right he,Perm.one_apply,station_join] at hn
    rw [Perm.one_apply,station_join]
    exact (B.vigil_flip h hc ha c b _ a hq hn).2

end Book
end Mott
