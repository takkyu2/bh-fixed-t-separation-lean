module

public import Sweep.CylinderMarks
public import Mott.PlotTree

/-! # Projecting the space-time tree back to each spatial strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Cylinder
set_option synthInstance.maxSize 512

open BoxGrid
variable {Ω κ : Type} {b c d k n r R H a m : ℕ}
  {x y z X Y Z : Node} {U V W : Finset Node}
  {P : Weighted Ω} {D θ ε : ℝ} {test : Ω → Node → Prop}


variable {A Q : Node → Prop} {G : ℕ → Node → Prop}


variable {A₀ : Fin m → Point → Prop} {u : Fin m} {i : ℕ} {X₀ : Point} {o : Point}

theorem intact_project (hb : 0 < b)
    (h : intact b (pad A₀) k (u.val / b^k,X₀)) :
    ready b (A₀ u) k X₀ := by
  induction k generalizing X₀ with
  | zero =>
    simp only [pow_zero,Nat.div_one,intact_zero,pad_at] at h
    exact ready_zero.mpr h
  | succ k ih =>
    rw [intact] at h
    rw [ready]
    rintro ⟨v,w,hn,hv,hw⟩
    let f := fun a : Site b => ((⟨(u.val/b^k) % b,Nat.mod_lt _ hb⟩,a) : Digit b)
    have he (a) :
        below b (u.val / b^(k+1),X₀) (f a) = (u.val / b^k,child b X₀ a) := by
      apply Prod.ext
      · simp only [below,f,pow_succ,← Nat.div_div_eq_div_mul,Nat.div_add_mod']
      rfl
    apply h
    refine ⟨f v,f w,fun h' => hn (congrArg Prod.snd h'),?_,?_⟩
    · rw [he]; exact fun h' => hv (ih h')
    rw [he]; exact fun h' => hw (ih h')

theorem intact_empty (hi : m ≤ i*b^k) : intact b (pad A₀) k (i,X₀) := by
  induction k generalizing X₀ i with
  | zero =>
    rw [intact_zero]
    intro u hu
    rw [pow_zero,mul_one] at hi
    change u.val = i at hu
    omega
  | succ k ih =>
    rw [intact]
    rintro ⟨v,_,_,hv,_⟩
    apply hv
    apply ih (i := i*b+v.1.val)
    rw [pow_succ',← Nat.mul_assoc] at hi
    exact hi.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

theorem chain_project (hb : 0 < b)
    (h : chain b d o (pad A₀) k (u.val / b^k,X₀)) :
    spine b d o (ready b (A₀ u)) k X₀ := by
  refine ⟨h.1, fun j hj => intact_project hb ?_⟩
  rw [pow_add,← Nat.div_div_eq_div_mul]
  exact h.2 j hj

theorem chain_zero (hb : 0 < b) (h : chain b d o (pad A₀) 0 (u.val,X₀)) :
    Inside b d o (ready b (A₀ u)) X₀ :=
  spine_zero.mp (chain_project hb (by simpa using h))

def canopy (b d n : ℕ) (o : Point) (A : Node → Prop) :=
  ∀ X ∈ tiles (b^(d-n)) o, intact b A n (0,X)

theorem canopy.project (hb : 0 < b) (hm : m ≤ b^n) (h : canopy b d n o (pad A₀)) (u : Fin m) :
    topClear b d n o (A₀ u) := by
  intro X hx
  apply intact_project hb
  rw [Nat.div_eq_of_lt (u.isLt.trans_le hm)]
  exact h X hx

theorem canopy.above (hb : 0 < b) (hm : m ≤ b^n) (h : canopy b d n o (pad A₀))
    (hn : n ≤ k) (hk : k ≤ d) (hx : X₀ ∈ tiles (b^(d-k)) o) :
    intact b (pad A₀) k (0,X₀) := by
  induction hn generalizing X₀ with
  | refl => exact h _ hx
  | @step k hn ih =>
    rw [intact]
    rintro ⟨v,_,_,hv,_⟩
    have hv' : child b X₀ v.2 ∈ tiles (b^(d-k)) o := by
      rw [mem_tiles (by positivity),show d-k = d-(k+1)+1 by omega,pow_succ',parent_mul,parent_child]
      exact (mem_tiles (by positivity)).mp hx
    apply hv
    simp only [below,Nat.zero_mul,Nat.zero_add]
    rcases Nat.eq_zero_or_pos v.1.val with he|he
    · rw [he]; exact ih (by omega) hv'
    exact intact_empty ((hm.trans (Nat.pow_le_pow_right hb hn)).trans
      (Nat.le_mul_of_pos_left _ he))

theorem canopy.chain (hb : 0 < b) (hm : m ≤ b^n) (h : canopy b d n o (pad A₀))
    (hn : n ≤ k) (hk : k ≤ d) (hx : X₀ ∈ tiles (b^(d-k)) o) :
    Cylinder.chain b d o (pad A₀) k (0,X₀) := by
  refine ⟨hx,?_⟩
  intro j hj
  simp only [up,Nat.zero_div]
  apply h.above hb hm (by omega) (by omega)
  rw [show d-(k+j) = d-k-j by omega]
  exact tiles_up hb hj hx

end Mott.Cylinder
