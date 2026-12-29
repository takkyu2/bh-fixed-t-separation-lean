module

public import Sweep.ArcEnergy

/-! # Stopping at the first distant cut on a pin-free cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {ι : Type} [DecidableEq ι] [Fintype ι] {N M p t : ℕ}
  {D : Switches ι (Port p N M)} {c : Toss ι} {P : Finset (Port p N M)}
  {z v w : Port p N M} {A : Port p N M → Prop}

def outing (z : Port p N M) (t : ℕ) (A : Port p N M → Prop) :
    Survey (Port p N M) := ⟨{z},N,t,fun _ => A⟩

def travels (g : Perm (Port p N M)) (z : Port p N M) (t : ℕ) (A : Port p N M → Prop) :=
  ∃ l ≤ t, A (back g z (l*(N+1)))

omit [Fintype ι] in
theorem Clocked.return_row (hc : Clocked D) {l : ℕ} (he : back (D.run c) z l = z) :
    ∃ k, l = k*(N+1) := by
  have hh := hc.back_time c z l
  rw [he] at hh
  have h : serial z.1+l ≡ serial z.1+0 [MOD (M+1)*(N+1)] := by
    have he' := rewind_mod z.1 l
    rw [← hh] at he'
    rw [Nat.ModEq,add_zero,he']
    exact (Nat.mod_eq_of_lt (finProdFinEquiv z.1).isLt).symm
  have hu : l ≡ 0 [MOD (M+1)*(N+1)] := Nat.ModEq.add_left_cancel' (serial z.1) h
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero (show l % ((M+1)*(N+1)) = 0 from hu)
  exact ⟨k*(M+1),hk.trans (by ring)⟩

omit [Fintype ι] in
theorem outing_dry (hc : Clocked D) (ht : travels (D.run c) z t A)
    (hl : ¬Live (D.run c) P z) :
    ∃ w, A w ∧ Dry (outing z t A) (D.run c) P z w := by
  let k := stopAt (D.run c) N t A z
  have hf : A (back (D.run c) z (k*(N+1))) := stop_success ht
  refine ⟨_,hf,rfl,rfl,?_,?_⟩
  · rintro ⟨u,hu,l,hl,hb,he⟩
    have hu' : u = z := mem_singleton.mp hu; subst u
    obtain ⟨i,rfl⟩ := hc.return_row he
    change i*(N+1) ≤ k*(N+1) at hb
    have hi := Nat.le_of_mul_le_mul_right hb (Nat.succ_pos _)
    have hp : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
    have ha : A (back (D.run c) z ((k-i)*(N+1))) := by
      conv at hf => arg 1; arg 3; rw [← Nat.add_sub_of_le hi,add_mul]
      rwa [back_add,he] at hf
    have hn : k ≤ k-i := stop_le (.inr ha)
    omega
  rintro v ⟨u,hu,l,_,_,rfl⟩ ⟨y,hy,hh⟩
  have hu' : u = z := mem_singleton.mp hu; subst u
  apply hl
  refine ⟨y,hy,?_⟩
  rw [back,show (D.run c).symm = (D.run c)⁻¹ from rfl,
    ← Perm.sameCycle_inv,Perm.sameCycle_pow_right,Perm.sameCycle_inv] at hh
  exact hh

end Mott

