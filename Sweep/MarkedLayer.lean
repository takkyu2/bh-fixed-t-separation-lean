module

public import Sweep.PriorCycle
public import Winding.Resistance

/-! # The marked circuit at an interior switch layer of a strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind.Signal
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M κ l₀ : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
  {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book (Fin (κ+1) × τ) L K n m p d} {j : B.Mark} {b : Fin (κ+1)}
  {v v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

variable (D : Signal B)


def service (α : Stamp N M ≃ τ) :=
  (Lane.level (B.panel D.aligned.follows) α).machine (Lane.next κ (Mott.turn D.π))

def onset (B : Book (Fin (κ+1) × τ) L K n m p d)
    (α : Stamp N M ≃ τ) (b : Fin (κ+1)) (h : Stamp N M) : Stamp n m :=
  (B.cal.layer (b,α h),0)

def placed (α : Stamp N M ≃ τ) (b : Fin (κ+1)) (h : Stamp N M) (a : Fin ((κ+1)*p)) :=
  D.active (onset B α b h) (Lane.view a).2

def orderOK (B : Book (Fin (κ+1) × τ) L K n m p d) (α : Stamp N M ≃ τ) :=
  StrictMono (fun i => B.cal.layer (Lane.order κ α i))

omit [NeZero L] [Fintype τ] in
theorem present_iff (ho : orderOK B α) (h : Stamp N M) (b : Fin (κ+1)) (a : Fin p) :
    D.placed α b h (Lane.join b a) ↔
      Live ((D.service α).run D.c) {Lane.initial κ N M D.root} (h,Lane.join b a) := by
  let G := B.panel D.aligned.follows
  let σ := B.contacts.replace D.c D.π
  let f := Lane.vehicle G α D.c (Mott.turn D.π)
  obtain ⟨x,rfl⟩ := (Lane.prior G α D.c B.cal.layer b h).surjective a
  have hm : markPort D.π (onset B α b h) (Lane.prior G α D.c B.cal.layer b h x) =
      markPort σ (onset B α b h) x := by
    rw [markPort,markPort,onset,B.offset_layer D.aligned.follows D.c,Perm.mul_apply]
    rfl
  have ht := Lane.prior_cycle G α D.c B.cal.layer ho (Mott.turn D.π) x b h
  have hz := mark_same σ (onset B α b h) x
  rw [placed,Lane.view_join,active,hm,wire,mem_loop]
  simp only [Live,mem_singleton,exists_eq_left]
  rw [path,net,Contacts.circuit_run]
  constructor
  · intro he
    have hh := (dial_section σ D.root x).mp (he.trans hz.symm)
    refine Perm.SameCycle.trans ?_ ht
    refine follow (A := fun i => f.SameCycle (Lane.initial κ N M D.root) (Lane.initial κ N M i))
      .rfl hh ?_
    intro i hi
    change f.SameCycle _ (Lane.initial κ N M (Mott.turn (B.contacts.replace D.c D.π) i))
    rw [← B.cyclic_return α D.aligned.follows D.c ho]
    exact Perm.sameCycle_pow_right.mpr hi
  intro he
  exact ((dial_section σ D.root x).mpr (B.return_physical α D.aligned.follows D.c ho
    (he.trans ht.symm))).trans hz

omit [NeZero L] [Fintype τ] in
theorem placed_iff (ho : orderOK B α) (he : (Lane.view a).1 = b) (h : Stamp N M) :
    D.placed α b h a ↔ Live ((D.service α).run D.c) {Lane.initial κ N M D.root} (h,a) := by
  have hh := D.present_iff ho h b (Lane.view a).2
  rwa [← he,Lane.join_view,he] at hh

end Mott.Wind.Signal

