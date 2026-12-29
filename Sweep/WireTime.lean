module

public import Sweep.SegmentTime
public import Sweep.WireSection

/-! # Unfolding each virtual port over one physical leg -/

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

variable {f : Port p N M → ℝ} {o w : Node}


open Wind.Resolvent

variable {q l : ℕ} {σ : Toss ι → Wiring q} {Z₀ : Fin q ↪ Port p N M}
  [NeZero m]

structure Timetable (B₀ : Stack ι (Fin m) p N M H) (Z₀ : Fin q ↪ Port p N M)
    (σ : Toss ι → Wiring q) : Prop where
  tags : B₀.OrderedTags
  start_pos : ∀ i, (Z₀ i).1 = (0,0) ∧ (B₀.tag (Z₀ i).2).val = 0
  period : ∀ c i, (B₀.machine.run c ^ week m N M) (Z₀ i) = Z₀ (σ c i)
  capacity : p = m*q

namespace Timetable
variable (h₀ : Timetable B₀ Z₀ σ)
include h₀


omit [NeZero m] in
theorem first_pos (i : Fin q) : B₀.position (Z₀ i) = 0 := by
  simp [position,(h₀.start_pos i).1,(h₀.start_pos i).2]

theorem next_pos (c : Toss ι) (z : Port p N M)
    (hz : B₀.position z + 1 < week m N M) :
    B₀.position (B₀.machine.run c z) = B₀.position z + 1 := by
  rw [position,position,B₀.clock.phase,h₀.tags z _ ⟨c,rfl⟩]
  split
  next ht =>
    have he : serial z.1 + 1 = (M+1)*(N+1) := by
      rw [ht]; simp [terminal,serial_val]; ring
    rw [position,week,add_right_comm,he,add_comm,← Nat.succ_mul] at hz
    have hj : (B₀.tag z.2).val + 1 < m := Nat.lt_of_mul_lt_mul_right hz
    have hu : (finRotate m (B₀.tag z.2)).val = (B₀.tag z.2).val + 1 := by
      rw [finRotate_apply,← Nat.cast_one (R := Fin m),Fin.val_add,
        Fin.natCast_eq_mk (show 1 < m by omega)]
      exact Nat.mod_eq_of_lt hj
    rw [tick_serial,he,Nat.mod_self,hu,Nat.succ_mul,zero_add,add_right_comm _ _ 1,he,add_comm]
  next ht => rw [serial_tick ht,add_right_comm]

theorem pos_pow (c : Toss ι) (i : Fin q) (hl : l < week m N M) :
    B₀.position ((B₀.machine.run c ^ l) (Z₀ i)) = l := by
  induction l with
  | zero => simpa using h₀.first_pos i
  | succ l ih =>
    have he := ih (by omega)
    rw [pow_succ',Perm.mul_apply,h₀.next_pos _ _ (by rw [he]; exact hl),he]

theorem first_return (c : Toss ι) (i j : Fin q) (hl : l < week m N M)
    (he : (B₀.machine.run c ^ l) (Z₀ i) = Z₀ j) : l = 0 ∧ i = j := by
  have hp := h₀.pos_pow c i hl
  rw [he,h₀.first_pos] at hp
  subst l
  exact ⟨rfl,Z₀.injective he⟩


theorem index (c : Toss ι) (z : Port p N M) :
    ∃ a : Fin q, ∃ l < week m N M, (B₀.machine.run c ^ l) (Z₀ a) = z := by
  let F := fun t : Fin (week m N M) × Fin q => (B₀.machine.run c ^ t.1.val) (Z₀ t.2)
  have hi : Function.Injective F := by
    rintro ⟨l,a⟩ ⟨k,b⟩ h
    have he := congrArg B₀.position h
    dsimp only [F] at he h
    rw [h₀.pos_pow _ _ l.isLt,h₀.pos_pow _ _ k.isLt] at he
    obtain rfl : l = k := Fin.ext he
    exact Prod.ext rfl (Z₀.injective ((B₀.machine.run c ^ l.val).injective h))
  have hu : univ.image F = univ := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_image_of_injective _ hi,card_univ,card_univ]
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
    rw [Fintype.card_fin (week m N M)]
    simp only [Fintype.card_fin,week]
    rw [h₀.capacity]; exact le_of_eq (by ring)
  have hz := mem_univ z
  rw [← hu] at hz
  obtain ⟨⟨l,a⟩,_,he⟩ := mem_image.mp hz
  exact ⟨a,l.val,l.isLt,he⟩

theorem trail (c : Toss ι) (i : Fin q) (hl : l < week m N M) :
    Arc (B₀.machine.run c) (levelSet Z₀) (Z₀ i) ((B₀.machine.run c ^ l) (Z₀ i)) := by
  induction l with
  | zero => exact .start (mem_levelSet _ _)
  | succ l ih =>
    have hh := ih (by omega)
    rw [pow_succ',Perm.mul_apply]
    apply hh.pass
    intro hm
    obtain ⟨j,hj⟩ := from_levelSet hm
    rw [← Perm.mul_apply,← pow_succ'] at hj
    exact Nat.succ_ne_zero _ (h₀.first_return c i j hl hj.symm).1

theorem section_map :
    ∃ v, SectionMap B₀.machine Z₀ σ v ∧
      ∀ c z, ∃ l < week m N M, (B₀.machine.run c ^ l) (Z₀ (v c z)) = z := by
  choose v hv using h₀.index
  refine ⟨v,⟨?_,?_⟩,hv⟩
  · intro c z
    obtain ⟨l,hl,he⟩ := hv c z
    have hh := h₀.trail c (v c z) hl
    rwa [he] at hh
  intro c a
  have hw : 0 < week m N M := by unfold week; have := NeZero.pos m; positivity
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  have he := h₀.period c a
  rw [hl,pow_succ',Perm.mul_apply] at he
  refine ⟨mem_levelSet _ _,?_⟩
  rw [← he,symm_apply_apply]
  exact h₀.trail _ _ (by omega)

end Timetable

end Stack
end Atlas
end Mott
