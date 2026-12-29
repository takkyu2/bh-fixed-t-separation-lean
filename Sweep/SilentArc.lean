module

public import Sweep.DryArc

/-! # A unit current from the source to the far end of a fixed arc -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {ι α : Type} [DecidableEq ι] [Fintype ι]
  {D : Switches ι α} {c : Toss ι} {Y : Survey α} {P : Finset α} {z v w : α}

variable [DecidableEq α]

namespace Dry
variable (h : Dry Y (D.run c) P z w) (I : Current Y D (insert z P) c)

include h I

theorem through : I.inflow w = I.inflow z := by
  have ht (l : ℕ) (hl : l ≤ Y.length (D.run c) z) :
      I.inflow (back (D.run c) z l) = I.inflow z := by
    induction l with
    | zero => rw [back_zero]
    | succ l ih =>
      have hb := Y.locks (g := D.run c) (h.start.symm ▸ mem_singleton_self z)
        (Nat.succ_pos l) hl
      rw [I.relay (h.misses hb),← I.line hb,apply_back]
      exact ih (by omega)
  rw [← h.target]; exact ht _ le_rfl

def silent : Current Y D (insert w (insert z P)) c where
  outflow x := if Y.locked (D.run c) x then 0 else I.outflow x
  inflow x := if Y.locked (D.run c) ((D.run c).symm x) then 0 else I.inflow x
  cost := I.cost
  out_unit x := by split; exact ⟨le_rfl,zero_le_one⟩; exact I.out_unit _
  in_unit x := by split; exact ⟨le_rfl,zero_le_one⟩; exact I.in_unit _
  positive := I.positive
  total := I.total
  pin {x} hx := by
    split
    next hl =>
      rw [flag_zero]
      rw [h.start]
      exact fun he => h.fresh (mem_singleton.mp he ▸ hl)
    next hl =>
      rcases mem_insert.mp hx with rfl|hh
      · by_cases ht : Y.length (D.run c) z = 0
        · have he := h.target
          rw [ht,back_zero] at he
          exact I.pin (mem_insert.mpr (.inl he.symm))
        exact (hl (h.path.mpr ⟨_,Nat.pos_of_ne_zero ht,le_rfl,h.target⟩)).elim
      exact I.pin hh
  relay hx := by
    rw [h.before hx,I.relay (fun he => hx (mem_insert_of_mem he))]
  occupied hx := by
    split at hx
    · exact (lt_irrefl _ hx).elim
    exact (I.occupied hx).mono (subset_insert _ _)
  line {x} hx := by rw [symm_apply_apply,ite_eq_left hx,ite_eq_left hx]
  climb x := by
    rw [symm_apply_apply]
    by_cases hl : Y.locked (D.run c) x
    · left; rw [ite_eq_left hl,ite_eq_left hl]
    rw [ite_eq_right hl,ite_eq_right hl]
    rcases I.climb x with he|⟨v,hv,hn,ht⟩
    · exact .inl he
    exact .inr ⟨v,hv,hn,by rw [ite_eq_right hn]; exact ht⟩
  idle x hx := by rw [symm_apply_apply,I.idle _ hx]
  change i x hx := by
    rw [symm_apply_apply]
    split
    · rw [sub_zero,zero_pow (by decide)]
      exact mul_nonneg zero_le_two (I.positive _)
    exact I.change i x hx
  gap i hi := by
    rw [ite_eq_right (hi _ (.inl rfl)).2,ite_eq_right (hi _ (.inr rfl)).2]
    apply I.gap
    intro x hx
    obtain ⟨⟨y,hy,he⟩,hn⟩ := hi x hx
    refine ⟨?_,hn⟩
    rcases mem_insert.mp hy with rfl|hy
    · exact ⟨z,mem_insert_self _ _,(show (D.run c).SameCycle z _ from by
        rw [← h.target,back,show (D.run c).symm = (D.run c)⁻¹ from rfl,
          ← Perm.sameCycle_inv,Perm.sameCycle_pow_right]).trans he⟩
    exact ⟨y,hy,he⟩

theorem silent_out (hp : 0 < (h.silent I).outflow v) : ¬Y.locked (D.run c) v := by
  intro hl
  simp [silent,hl] at hp

theorem silent_in : (h.silent I).inflow w = I.inflow z := by
  simp only [silent,ite_eq_right h.entry,h.through I]

end Dry
end Mott

