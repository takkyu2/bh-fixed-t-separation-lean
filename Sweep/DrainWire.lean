module

public import Sweep.CloseCharge

/-! # Dirichlet form of the outgoing potential on a closed subsystem -/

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


omit [Fintype α] in
theorem wire_sum (hf : ∀ z, f z ∈ C ↔ z ∈ C) (u : α → ℝ) (z : C) :
    (∑ y : C, wire f C z y * (u z - u y)^2) = (u z - u (f z))^2 := by
  let t : C := ⟨f z,(hf _).mpr z.property⟩
  have he (y : C) : f z = y.val ↔ t = y := by rw [← Subtype.val_inj]
  simp [wire,he,t]

omit [Fintype ι] in
theorem wire_power (hb : D.Built) (hm : mesh (D.run c) C = C) (u : α → ℝ) :
    Sweep.Chain.energy (live D C c) (datum C u) =
      (1/2:ℝ) * ((∑ z ∈ C, (u z - u (D.run c z))^2) +
        ∑ z ∈ C, (u z - u (D.run (complement D C c) z))^2) := by
  simp only [Sweep.Chain.energy,live,datum,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,
    mul_assoc,add_mul,← mul_sum,sum_add_distrib,wire_sum (closed hm),
    wire_sum (complement_closed D hb hm)]
  rw [← sum_attach C (fun z => (u z - u (D.run c z))^2),
      ← sum_attach C (fun z => (u z - u (D.run (complement D C c) z))^2),attach_eq_univ]

omit [Fintype ι] [Fintype α] in
theorem flat_comp (hb : D.Built) (hu : Flat D B c u) (hs : C ⊆ B) (z : α) :
    u (D.run (complement D C c) z) = u (D.run c z) := by
  rcases split_at D C z with ha|⟨i,hl,hr,hz⟩
  · rw [complement_single D hb _ ha]
  obtain ⟨he,hf⟩ := complement_pair D hb c hl hr
  rcases hz with rfl|rfl
  · rw [he,hu i (hs hl) (hs hr)]
  rw [hf,hu i (hs hl) (hs hr)]

omit [Fintype ι] in
theorem outgoing_power (hb : D.Built) (hi : Isolated D B C c) (hu : Flat D B c u) (a : ℝ) :
    Sweep.Chain.energy (live D C c) (datum C fun z => u (D.run c z) - a) =
      ∑ z ∈ C, (u z - u (D.run c z))^2 := by
  have hm := mesh_invariant hi.2.1
  let d := complement D C c
  let v := fun z => (u z - u (D.run c z))^2
  have he (z) : (u (D.run c z) - a - (u (D.run c (D.run (complement D C c) z)) - a))^2 = v (D.run d z) := by
    unfold v
    rw [sub_sub_sub_cancel_right,flat_comp D hb hu hi.1 z]
  rw [wire_power D hb hm]
  simp only [he]
  simp only [sub_sub_sub_cancel_right]
  change 1/2 * ((∑ z ∈ C, v (D.run c z)) + ∑ z ∈ C, v (D.run d z)) = ∑ z ∈ C, v z
  unfold d
  rw [rotate hm v,rotate (mesh_invariant (complement_closed D hb hm)) v]
  ring

end Mott.Wind.Resolvent
