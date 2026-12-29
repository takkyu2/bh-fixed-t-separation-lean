module

public import Sweep.CellVacancy
public import Mott.FaceCount

/-! # Uniform projection of the coarse safe zone and its complement -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


open BoxGrid Cylinder
namespace Atlas.Layout

variable {Ω : Type} {H l j k n m L r : ℕ} {ℓ : Layout H} {x y : Point}
  {A : Node → Prop} {Q : Weighted Ω} {D θ : ℝ} {test : Ω → Fin m → Point → Prop}

def clear4 (ℓ : Layout H) (k n : ℕ) (A : Node → Prop) :=
  Safe (ℓ.sideAt k) (radius ℓ k n) (ℓ.rooted A k)

theorem clear4.slice {A₀ : Fin m → Point → Prop} (h : ℓ.clear4 k n (Cylinder.pad A₀) x)
    (hw : m ≤ ℓ.b^k) (i : Fin m) : ℓ.clear k n (A₀ i) x := by
  intro y hy
  apply chain_project ℓ.base_pos
  rw [Nat.div_eq_of_lt (i.isLt.trans_le hw)]
  exact h y hy

theorem clear4.covered (h : ℓ.clear4 k n A x) (hn : 8*(r+1) ≤ n) (w : Node)
    (hw : w.1 < m) (hr : m ≤ ℓ.b^k)
    (hx : Near (reach (ℓ.b^k) r) (parent H x) w.2) :
    Cylinder.chain ℓ.b ℓ.d ℓ.o A k (up (ℓ.b^k) w) := by
  let y := fun i => w.2 i * H
  have he : parent H y = w.2 := by
    funext i
    exact Nat.mul_div_cancel _ ℓ.width
  have ht := distance_to_tile (x := x) (y := y) ℓ.width (by rwa [he])
  have hf := h y (ht.mono (cover_radius ℓ.base_pos hn))
  rw [up,Nat.div_eq_of_lt (hw.trans_le hr)]
  rw [sideAt,parent_mul,he] at hf
  exact hf

theorem noise4
    (ht : Scarcity ℓ.b ℓ.n 1 Q (fun ω => Cylinder.pad (test ω)) 1 θ)
    (ht' : θ ≤ 1/2) (hk : k ≤ ℓ.n) (hm : m ≤ ℓ.b^ℓ.n)
    (hx : ℓ.clear4 k n A x) :
    Q.event (fun c => ¬canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad (test c)) ∨
      ¬ℓ.clear4 k n (Cylinder.pad (test c)) x) ≤ ℓ.noise k n θ := by
  refine (Q.event_or _ _).trans (add_le_add (ht.roof _ _) ?_)
  let W := ball (radius ℓ k n) x
  let e := fun y => fallen ℓ.b ℓ.d ℓ.o (fun ω => Cylinder.pad (test ω)) k (parent (ℓ.sideAt k) y)
  refine (Q.event_union W e ?_).trans ?_
  · intro c _ h
    obtain ⟨y,hy⟩ := not_forall.mp h
    obtain ⟨hy,he⟩ := not_imp.mp hy
    exact ⟨y,mem_ball.mpr hy,he⟩
  have he (y) (hy : y ∈ W) := ht.drop ht' hm ℓ.height hk (hx y (mem_ball.mp hy)).1
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ball_card _ _)) ?_
  have := ht.rate; unfold upperLoss; positivity

variable [NeZero L]

theorem zoned.obscured4 (hz : ℓ.zoned L) (hj : j ≤ ℓ.d) (m : ℕ) (A : Node → Prop) :
    (ℓ.whole L).eval (fun s => flag (¬ℓ.clear4 j m A (coords s))) ≤
      ℓ.fringe j m + ℓ.bulk j m * ℓ.vacancy4 A j := by
  rw [vacancy4,← hz.parent_eval hj,hz.shade (fun x => ¬ℓ.clear4 j m A x),
    hz.shade (fun x => ¬ℓ.rooted A j (parent (ℓ.sideAt j) x))]
  rw [div_le_iff₀ ℓ.space_pos,add_mul,mul_assoc,div_mul_cancel₀ _ ℓ.space_pos.ne']
  have hs : ℓ.fringe j m * ℓ.space = ↑(6*radius ℓ j m*(ℓ.sideAt ℓ.d)^2:ℕ) := by
    have h := ℓ.side_pos ℓ.d
    unfold fringe space; push_cast
    field_simp
  rw [hs,bulk,mul_comm (↑((2*radius ℓ j m+1)^3:ℕ):ℝ),← Nat.cast_mul,← Nat.cast_add]
  apply Nat.cast_le.mpr
  convert drain (ℓ.sideAt ℓ.d) (ℓ.sideAt j) (radius ℓ j m) ℓ.o (ℓ.rooted A j) using 2
  · ext x; simp only [mem_filter]; rfl
  congr 2
  ext x; simp only [mem_filter]; rfl

end Atlas.Layout
end Mott
