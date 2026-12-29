module

public import Sweep.BondJet
public import Winding.Recorder

/-! # Paired additive counters for products of two squared displacements -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Twin
set_option synthInstance.maxSize 512

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {K p n m : ℕ}
variable {A' : Type} [Fintype A']


abbrev Index := Three × Three
abbrev Pick (p : ℕ) := Finset (Fin p) × Finset (Fin p)
abbrev JetFrame (S : Type) [Fintype S] (p : ℕ) := (Occ S p × Wiring p) × Index
abbrev Store (S : Type) (p : ℕ) := Config S p × Index
abbrev Family (S : Type) (p : ℕ) := Pick p → Matrix (Store S p) (Store S p) ℝ

def start : Index := (0,0)
def finishAt : Index := (2,2)

def meter (a : ℝ × ℝ) : Matrix Index Index ℝ :=
  Matrix.of fun i j => jet a.1 i.1 j.1 * jet a.2 i.2 j.2

@[simp] theorem meter_zero : meter 0 = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [meter,Matrix.one_apply]
  split <;> split <;> simp_all

theorem meter_add (x y : ℝ × ℝ) : meter (x+y) = meter x * meter y := by
  ext i j
  simp only [meter,of_apply,Prod.fst_add,Prod.snd_add,jet_add,Matrix.mul_apply,
    Fintype.sum_prod_type,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

@[simp] theorem meter_read (x : ℝ × ℝ) :
    meter x start finishAt = x.1^2 * x.2^2 := rfl

def tags (C : Pick p) (τ : Wiring p) (d : Vector p) :=
  (tagged C.1 τ d,tagged C.2 τ d)

omit [Fintype A] in
theorem tags_cons (C : Pick p) (τ : Wiring p) (π : A → Wiring p)
    (d : A → Vector p) (a : A) (w : Fin n → A) :
    tags C τ (paths π d (Fin.cons a w)) =
      tags C τ (d a) + tags C (π a * τ) (paths π d w) := by
  simp only [tags,tagged_cons]
  rfl

def inputs (p : ℕ) (δ : S → S → ℝ) (C : Pick p) (x y : Config S p) :=
  (raw p δ C.1 x y,raw p δ C.2 x y)

def framed (K : Matrix (Store S p) (Store S p) ℝ) : Matrix (JetFrame S p) (JetFrame S p) ℝ :=
  Matrix.of fun x y => K (place x.1.1 ∘ x.1.2,x.2) (place y.1.1 ∘ y.1.2,y.2) / seamFactor y.1.1

theorem framed_mul (K J : Matrix (Store S p) (Store S p) ℝ) :
    framed (K*J) = framed K * framed J := by
  ext ⟨⟨u,τ⟩,i⟩ ⟨⟨v,υ⟩,j⟩
  rw [framed,of_apply,Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Fintype.sum_prod_type,Fintype.sum_prod_type,sum_places]
  rw [sum_div]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun ρ _ => ?_
  rw [sum_div,sum_div]
  exact sum_congr rfl fun k _ => by simp only [framed,of_apply]; ring

theorem framed_pow (K : Matrix (Store S p) (Store S p) ℝ) (n : ℕ) :
    framed (K^(n+1)) = framed K ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',framed_mul,ih,← pow_succ']

end Mott.Wind.Twin
