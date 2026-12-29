module

public import Sweep.CloseMix
public import Sweep.CloseRest

/-! # Conditional factorization by an involution on two independent copies -/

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


theorem change_in (hb : D.Built) (hc : mesh (D.run c) P = B) (hd : mesh (D.run d) P = B) :
    mesh (D.run (mix (changeSet D B) c d)) P = B :=
  mesh_same hd fun z hz => by rw [change_values D hb hc hd,ite_eq_left hz]

theorem remix_in (hb : D.Built) (c d : Toss ι) :
    let S := changeSet D B
    mesh (D.run (mix S c d)) P = B ∧ mesh (D.run (mix S d c)) P = B ↔
      mesh (D.run c) P = B ∧ mesh (D.run d) P = B := by
  let S := changeSet D B
  have hh (a b : Toss ι) : mix S (mix S a b) (mix S b a) = a := by
    funext i; by_cases h : i ∈ S <;> simp [mix,h]
  refine ⟨fun ⟨hc,hd⟩ => ?_,fun ⟨hc,hd⟩ => ⟨change_in D hb hc hd,change_in D hb hd hc⟩⟩
  simpa only [show changeSet D B = S from rfl,hh] using
    And.intro (change_in D hb hc hd) (change_in D hb hd hc)

theorem mix_eval (S : Finset ι) (F H J K : Toss ι → ℝ)
    (he : ∀ c d, F (mix S c d) * H (mix S d c) = J c * K d) :
    (fair ι).law.eval F * (fair ι).law.eval H = (fair ι).law.eval J * (fair ι).law.eval K := by
  let C := fair ι
  let w (p : Toss ι × Toss ι) := C.law.w p.1 * C.law.w p.2 * (F p.1 * H p.2)
  have hh := Equiv.sum_comp (Coins.remix S) w
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  have ht (x y) : Coins.remix S (x,y) = (mix S x y,mix S y x) := rfl
  simp only [w,ht] at hh
  simp only [C.mix_prod,he] at hh
  simp only [mul_mul_mul_comm (C.law.w _)] at hh
  simp only [Weighted.eval,Coins.law,sum_mul]
  simp only [mul_sum]
  exact hh.symm

theorem closed_product (hb : D.Built) (hn : x ∉ B)
    (w : Finset α → ℝ) (u : (α → Finset α) → ℝ) (P : Finset α) :
    let C := (fair ι).law
    let e := fun c => flag (mesh (D.run c) P = B)
    let a := fun c => w (loop (D.run c) x)
    let b := fun c => u (shard (D.run c) P)
    C.eval (fun c => e c * (a c * b c)) * chance D B P =
      C.eval (fun c => e c * a c) * C.eval (fun c => e c * b c) := by
  dsimp only [chance,Weighted.event_flag]
  refine mix_eval (changeSet D B) _ _ _ _ fun c d => ?_
  have hh := remix_in D (B := B) (P := P) hb c d
  dsimp only at hh
  by_cases h : mesh (D.run c) P = B ∧ mesh (D.run d) P = B
  · obtain ⟨hc,hd⟩ := h
    obtain ⟨h₁,h₂⟩ := hh.mpr ⟨hc,hd⟩
    rw [flag_one hc,flag_one hd,flag_one h₁,flag_one h₂]
    have hl : loop (D.run c) x = loop (D.run (mix (changeSet D B) c d)) x := by
      apply loop_same
      intro z hz
      have hn' : z ∉ B := by
        subst B
        exact fun hx => disjoint_left.mp (apart hn) hx hz
      rw [change_values D hb hc hd,ite_eq_right hn']
    have ha : shard (D.run d) P = shard (D.run (mix (changeSet D B) c d)) P := by
      funext a
      apply shard_same
      intro z hz
      rw [change_values D hb hc hd,ite_eq_left (hd ▸ shard_subset _ _ _ hz)]
    rw [← hl,← ha]; ring
  have h' := mt hh.mp h
  rw [not_and_or] at h h'
  rcases h with hc|hd <;> rcases h' with hl|hr <;>
    simp only [flag, *,ite_false,zero_mul,mul_zero]

end Mott.Wind.Resolvent
