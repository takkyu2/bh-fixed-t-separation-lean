module

public import Sweep.Confined

/-! # Separated windows in the joint space and periodic time metric -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


variable {X Y : Finset (Site L)} {l u : Fin (m+1)} {x y : Site L}
  {b f : Fin (k+1)} {z : Film (Site L) K n m}
  {r w h s : ℝ} {R : ℕ} {ι : Type} {I : Finset ι}
  {W : ι → Finset (Site L)} {J : ι → Fin (k+1)}


namespace Weeks
variable {E : Weeks k l₀ m} {c e v : Cell (Site L) m}
  {A : Finset (Cell (Site L) m)}

def gap (c e : Cell (Site L) m) := max (separation c.2 e.2) (ringSep c.1 e.1)

@[simp] theorem gap_self (c : Cell (Site L) m) : gap c c = 0 := by simp [gap,ringSep]

theorem gap_step (c : Cell (Site L) m) (he : v ∈ ((cubicGraph L).cylinder m).hood e) :
    gap c v ≤ gap c e + 1 := by
  have := temporal_step c.1 he
  have := cylinder_sep c.2 he
  unfold gap
  omega

theorem gap_triangle (c v e : Cell (Site L) m) : gap c e ≤ gap c v + gap e v := by
  have ht := ringSep_triangle c.1 v.1 e.1
  have he : ringSep v.1 e.1 = ringSep e.1 v.1 := by rw [ringSep,Nat.dist_comm]; rfl
  rw [he] at ht
  have hs := sep_triangle c.2 v.2 e.2
  rw [sep_symm v.2] at hs
  unfold gap
  omega

theorem level (ha : ((cubicGraph L).cylinder m).Connected A)
    (hx : c ∈ A) (hy : e ∈ A) (h : R ≤ gap c e) : ∃ v ∈ A, gap c v = R := by
  by_contra hn
  let B := A.filter fun v => gap c v < R
  have hn' (v) (hv : v ∈ A) : gap c v ≠ R := fun e => hn ⟨v,hv,e⟩
  have hs : ((cubicGraph L).cylinder m).Sealed A B := by
    intro v hv u hu he
    have ht := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨hu,lt_of_le_of_ne
      ((gap_step c he).trans (Nat.succ_le_of_lt ht)) (hn' u hu)⟩
  have hp : 0 < R := Nat.pos_of_ne_zero (fun h => hn' _ hx ((gap_self c).trans h.symm))
  have hc : c ∈ B := mem_filter.mpr ⟨hx,(gap_self c).trans_lt hp⟩
  have hh := ha.2 _ hx B hs (fun v _ hv => (mem_singleton.mp hv).symm ▸ hc) hy
  exact not_lt.mpr h (mem_filter.mp hh).2

theorem wide_gap (hr : 2*R ≤ l₀+1) (hh : Cylinder.Gap (k+1) b.val f.val)
    (hl : E.slot b l) (hu : E.slot f u) : 2*R ≤ ringSep l u := by
  have hm := E.size
  rw [Nat.succ_mul] at hm
  obtain ⟨h₁,h₂⟩ := hl; obtain ⟨h₃,h₄⟩ := hu
  rw [Nat.succ_mul] at h₂ h₄
  unfold ringSep Nat.dist
  rcases hh with hh|hh <;>
    have h₅ := Nat.mul_le_mul_right (l₀+1) (Nat.succ_le_of_lt hh.1) <;>
    have h₆ := Nat.mul_le_mul_right (l₀+1) (Nat.succ_le_of_lt hh.2) <;>
    simp only [Nat.succ_mul,Nat.add_mul] at h₅ h₆ <;> omega

end Weeks
end Mott
