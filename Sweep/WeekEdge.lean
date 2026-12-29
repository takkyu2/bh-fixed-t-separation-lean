module

public import Sweep.Weeks

/-! # Last step and relabeling across the physical temporal seam -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


namespace Weeks
variable (h : Weeks k l₀ m) {b : Fin (k+1)} {l : Fin (m+1)}
  {u t : Stamp n m}

theorem between (hl : h.slot b t.1) (h₁ : serial (h.cut (n := n) b) ≤ serial u)
    (h₂ : serial u ≤ serial t) : h.slot b u.1 := by
  have h₃ := layer_le_of_serial h₁
  exact ⟨by simpa [cut,Fin.le_def] using h₃,
    lt_of_le_of_lt (layer_le_of_serial h₂ : u.1.val ≤ t.1.val) hl.2⟩

@[simp] theorem zero : h.cut (n := n) 0 = (0,0) := by
  exact Prod.ext (Fin.ext (by simp [cut])) rfl

theorem final (b : Fin (k+1)) :
    h.last (n := n) b = terminal n m ↔ b = Fin.last k := by
  have he : h.last (n := n) (Fin.last k) = terminal n m := by
    have hs := h.size
    rw [Nat.succ_mul] at hs
    exact Prod.ext (Fin.ext (by simp [last,terminal]; omega)) rfl
  refine ⟨fun hb => ?_,fun hb => hb.symm ▸ he⟩
  have hh : h.time b (Fin.last _) = h.time (Fin.last k) (Fin.last _) :=
    congrArg Prod.fst (hb.trans he.symm)
  exact h.single (h.at_time b (Fin.last _)) (by rw [hh]; exact h.at_time _ _)

theorem rotate (b : Fin (k+1)) :
    tick n m (h.last b) = h.cut (finRotate _ b) := by
  by_cases hb : b = Fin.last k
  · rw [(h.final _).mpr hb,hb,finRotate_last,zero]; simp [terminal]
  have h₁ : b.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt)
    (fun he => hb (Fin.ext he))
  have h₂ : (h.time b (Fin.last _)).val < m := by
    apply Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Fin.isLt _))
    exact fun he => hb ((h.final (n := n) b).mp (Prod.ext (Fin.ext he) rfl))
  rw [last,tick_edge,cut,finRotate_of_lt h₁,finRotate_of_lt h₂]
  refine Prod.ext (Fin.ext ?_) rfl
  simp [Nat.succ_mul,Nat.add_assoc]

theorem relabel (π : Reel p n m) (b : Fin (k+1)) (a : Fin p) :
    dial π (markPort π (h.last b) a) =
      markPort π (h.cut (finRotate _ b)) (Lane.move (turn π) b a) := by
  simp only [mark_step,h.rotate,h.final,Lane.move]

end Weeks
end Mott
