module

public import Sweep.RowSeed

/-! # Pulling both anchor rows back to distinct sites in one tile -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime
open scoped Fin.NatCast

variable {E : Type} {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

open Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}
  {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}
  {C : ℕ} {ε q δ : ℝ}

variable {V : Finset Point} {f : Point → Point}
variable [Fintype ι]

variable {L g u Z₀ m k t : ℕ} {ζ η ρ : ℝ} {α : Fin p}
  {D₀ : Toss ι → Prop}



variable {i₀ : Fin (M+1)} {l j : ℕ} {Q : Toss ι → Point → ℝ}
  {centres : Site t → Point → Point}


def DeepTile (M : ℕ) (ℓ : Layout H) (t : ℕ) :=
  M*ℓ.B + 100*ℓ.B ≤ H/8 ∧ H ≤ 4*t ∧ t ≤ H/2

def midpoint (H : ℕ) (v : Site t) (X : Point) : Point :=
  fun j => X j * H + H/8 + (v j).val

theorem midpoint_dist (h : DeepTile M ℓ t) (v : Site t) (X : Point) :
    Deep H (M*ℓ.B+36*ℓ.B) X (midpoint H v X) := by
  obtain ⟨h₀,_,h₁⟩ := h
  intro j
  have := (v j).isLt
  unfold midpoint
  omega

theorem midpoint_valid (h : DeepTile M ℓ t) (v : Site t) (X : Point) :
    Deep H (36*ℓ.B) X (midpoint H v X) := by
  intro j
  have := midpoint_dist h v X j
  omega

def pointOn (H : ℕ) (X : Point) (d : ℕ) (v : Site t) : Point :=
  fun j => midpoint H v X j + d

theorem pointOn_inj (H : ℕ) (X : Point) (d : ℕ) : Function.Injective (pointOn (t := t) H X d) := by
  intro v w he
  ext j
  exact Nat.add_left_cancel (Nat.add_right_cancel (congrFun he j))

theorem pointOn_deep (h : DeepTile M ℓ t) (v : Site t) (X : Point) (d : Fin (ℓ.B+1)) :
    Deep H (M*ℓ.B) X (pointOn H X d.val v) :=
  (midpoint_dist h v X).shift
    (cluster_near (mem_image.mpr ⟨d,mem_univ _,rfl⟩ : pointOn H X d.val v ∈ cluster ℓ.B (midpoint H v X)))
    (by omega)

omit [Fintype ι] in
theorem interior_back (hs : F.OpenSound ℓ.B X) (hh : M*ℓ.B+3 ≤ H)
    (hd : Deep H (M*ℓ.B) X x) (i : Fin (M+1)) (c : Toss ι) :
    ∃ y ∈ tiles H X,
      back (F.machine.run c) (F.mark i x) (i.val*(N+1)) = F.mark 0 y := by
  obtain ⟨u,hu,he⟩ := venue_at hd.mem hs.pad
  have hle : i.val*ℓ.B ≤ M*ℓ.B := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨v,hv,hh'⟩ := hs.view.locate (W := i.val) le_rfl hs.speed (hu.mono (by omega))
    (back (F.machine.run c) (F.mark i x))
    (by rw [back_zero,Atlas.mark,Atlas.seats,Function.comp_apply,he])
    (fun _ => ⟨c,apply_back _ _ _⟩) (n := i.val*(N+1)) le_rfl
  have hn := Interior_near (X := X) hu hh' (by omega)
  rw [he] at hn
  refine ⟨venue H X v,(hd.shift hn (d := 0) (by omega)).mem,?_⟩
  have hi : (i.val : Fin (M+1)) = i := by rw [Fin.natCast_eq_mk i.isLt]
  rw [hv,Atlas.mark,cut,rewind_cut,hi,sub_self]
  rfl

omit [Fintype ι] in
theorem same_interior (c : Toss ι) {n : ℕ}
    (h : back (F.machine.run c) (F.mark i x) n = F.mark 0 y) :
    (F.machine.run c).SameCycle z (F.mark 0 y) ↔ (F.machine.run c).SameCycle z (F.mark i x) := by
  rw [← h,back,show (F.machine.run c).symm = (F.machine.run c)⁻¹ from rfl,
    ← Perm.sameCycle_inv,Perm.sameCycle_pow_right,Perm.sameCycle_inv]

end Mott.Wind
