module

public import Sweep.LaneOrder

/-! # Partitioning the physical clock into complete consecutive strips -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


structure Weeks (k l₀ m : ℕ) : Prop where
  size : m+1 = (k+1)*(l₀+1)

namespace Weeks
variable (h : Weeks k l₀ m) (D : Calendar τ l₀ d)
  {b f : Fin (k+1)} {l : Fin (m+1)}

def slot (_h : Weeks k l₀ m) (b : Fin (k+1)) (l : Fin (m+1)) :=
  b.val*(l₀+1) ≤ l.val ∧ l.val < (b.val+1)*(l₀+1)

def time (b : Fin (k+1)) (i : Fin (l₀+1)) : Fin (m+1) :=
  Fin.cast h.size.symm (finProdFinEquiv (b,i))

@[simp] theorem val (b) (i) : (h.time b i).val = b.val*(l₀+1)+i.val := by
  change i.val+(l₀+1)*b.val = _
  ac_rfl

theorem at_time (b) (i) : h.slot b (h.time b i) := by
  rw [slot,val,Nat.succ_mul]
  omega

theorem earlier (hb : b < f) (hl : h.slot b l) {u : Fin (m+1)} (hu : h.slot f u) : l < u :=
  hl.2.trans_le ((Nat.mul_le_mul_right _ (show b.val+1 ≤ f.val from hb)).trans hu.1)

theorem single (hb : h.slot b l) (hf : h.slot f l) : b = f := by
  exact le_antisymm (not_lt.mp fun he => (lt_irrefl _ (h.earlier he hf hb)))
    (not_lt.mp fun he => (lt_irrefl _ (h.earlier he hb hf)))

theorem strictly (b) : StrictMono (h.time b) := by
  intro i j hij
  rw [Fin.lt_def,val,val]
  exact Nat.add_lt_add_left hij _

theorem room_left (b) (i) : (h.time b (D.layer i)).val + d < (b.val+1)*(l₀+1) := by
  have he := D.room i
  unfold room at he
  rw [val,Nat.succ_mul]
  omega

def book : Calendar (Fin (k+1) × τ) m d where
  layer := ⟨fun x => h.time x.1 (D.layer x.2),by
    rintro ⟨b,i⟩ ⟨f,j⟩ he
    change h.time b (D.layer i) = h.time f (D.layer j) at he
    have hb : b = f := h.single (h.at_time b (D.layer i)) (he.symm ▸ h.at_time f (D.layer j))
    subst f
    exact Prod.ext rfl (D.layer.injective ((h.strictly _).injective he))⟩
  start x := by
    have hi : 0 < (D.layer x.2).val := Nat.pos_of_ne_zero (fun he => D.start _ (Fin.ext he))
    intro he
    have hh : (h.time x.1 (D.layer x.2)).val = 0 := congrArg Fin.val he
    rw [val] at hh
    omega
  room x := by
    have hh := h.room_left D x.1 x.2
    exact Nat.le_of_lt_succ (hh.trans_le ((Nat.mul_le_mul_right _ x.1.isLt).trans_eq h.size.symm))

theorem ordered (α : Stamp N M ≃ τ)
    (hs : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i)))) :
    StrictMono (fun i => (h.book D).layer (Lane.order k α i)) :=
  Lane.ordered (fun i => (h.strictly i).comp hs)
    (fun _ _ hij _ _ => h.earlier hij (h.at_time _ _) (h.at_time _ _))

def cut (h : Weeks k l₀ m) (b : Fin (k+1)) : Stamp n m := (h.time b 0,0)
def last (h : Weeks k l₀ m) (b : Fin (k+1)) : Stamp n m := (h.time b (Fin.last _),Fin.last _)

theorem in_slot {t : Stamp n m} (ht : h.slot b t.1) :
    serial (h.cut (n := n) b) ≤ serial t ∧ serial t ≤ serial (h.last (n := n) b) := by
  have h₁ := Nat.mul_le_mul_left (n+1) ht.1
  have h₂ := ht.2
  rw [Nat.succ_mul] at h₂
  have h₃ := Nat.mul_le_mul_left (n+1) (show t.1.val ≤ b.val*(l₀+1)+l₀ by omega)
  simp only [serial_val,cut,last,val,Fin.val_zero,Fin.val_last,Nat.add_zero]
  omega

end Weeks
end Mott
