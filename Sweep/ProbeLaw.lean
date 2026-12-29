module

public import Mott.Coefficient

/-! # Charge-sensitive integration and a local observable under deletion -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Catalogue
set_option synthInstance.maxSize 512

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω] [Fintype V]
  (F : Catalogue V Ω) {w w' : Ω → ℝ} {Q : Ω → ℤ}
  {D E T S : Finset V} {A : Finset Ω} {p : Ω} {x : V}

def read (w : Ω → ℝ) (Q : Ω → ℤ) (t : ℤ → ℝ) (S : Finset V) (k : ℤ) (f : Finset Ω → ℝ) :=
  F.massOn w (univ \ S) (fun A => t (k - charge Q A) * f A)

def Local (T : Finset V) (f : Finset Ω → ℝ) : Prop :=
  (∀ A, f A ∈ Set.Icc (0:ℝ) 1) ∧ ∀ A B : Finset Ω,
    (∀ p, (∃ y ∈ T, y ∈ F.supp p) → (p ∈ A ↔ p ∈ B)) → f A = f B

variable {f : Finset Ω → ℝ} {t : ℤ → ℝ} {k : ℤ}

omit [DecidableEq V] [DecidableEq Ω] [Fintype Ω] [Fintype V] in
theorem local_one (T : Finset V) : F.Local T (fun _ => 1) :=
  ⟨fun _ => ⟨zero_le_one,le_rfl⟩,fun _ _ _ => rfl⟩

theorem read_bounds (hw : ∀ p, 0 ≤ w p) (ht : ∀ j, 0 ≤ t j) (hf : F.Local T f) :
    0 ≤ F.read w Q t S k f ∧ F.read w Q t S k f ≤ F.read w Q t ∅ k (fun _ => 1) := by
  have hp (A : Finset Ω) : 0 ≤ ∏ p ∈ A, w p := prod_nonneg fun p _ => hw p
  simp only [read,sdiff_empty,mul_one,massOn]
  refine ⟨sum_nonneg fun A _ => mul_nonneg (hp A) (mul_nonneg (ht _) (hf.1 A).1),?_⟩
  exact (sum_le_sum fun A _ => mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (ht _) (hf.1 A).2) (hp A)).trans
      (sum_le_sum_of_subset_of_nonneg (F.bags_mono sdiff_subset)
        fun A _ _ => mul_nonneg (hp A) (ht _))

theorem read_delete (w : Ω → ℝ) (Q : Ω → ℤ) (t : ℤ → ℝ) (S : Finset V) (k : ℤ)
    (f : Finset Ω → ℝ) (x : V) :
    F.read w Q t S k f = F.read w Q t (insert x S) k f +
      ∑ p ∈ F.hits (univ \ S) x, w p * F.read w Q t (S ∪ F.ban p)
        (k - Q p) (fun A => f (insert p A)) := by
  have he : (univ \ insert x S) = (univ \ S).erase x := by ext; simp
  unfold read
  rw [F.deletion _ _ x,he]
  congr 1
  refine sum_congr rfl fun p hp => congrArg (w p * ·) ?_
  rw [← sdiff_sdiff]
  refine sum_congr rfl fun A hA => congrArg ((∏ p ∈ A, w p) * ·) ?_
  have hn := F.fresh (F.mem_hits.mp hp).1 hA
  simp only [charge,sum_insert hn,sub_add_eq_sub_sub]

def ignoreAt (x : V) (A : Finset Ω) := A.filter fun p => x ∉ F.supp p

omit [Fintype V] in
theorem ignoreAt_eq (hA : A ∈ F.bags D) (hx : x ∉ D) : F.ignoreAt x A = A := by
  refine filter_true_of_mem fun p hp h => hx ?_
  exact (F.mem_objects.mp ((F.mem_bags.mp hA).1 hp)).1 h

omit [DecidableEq Ω] [Fintype Ω] [Fintype V] in
theorem local_ignore (hf : F.Local (insert x T) f) : F.Local T (fun A => f (F.ignoreAt x A)) := by
  refine ⟨fun A => hf.1 _,fun A B h => hf.2 _ _ fun p hp => ?_⟩
  rw [ignoreAt,ignoreAt,mem_filter,mem_filter]
  by_cases hx : x ∈ F.supp p
  · simp [hx]
  obtain ⟨y,hy,hy'⟩ := hp
  have hy'' : y ∈ T := (mem_insert.mp hy).resolve_left fun e => hx (e ▸ hy')
  rw [h p ⟨y,hy'',hy'⟩]

omit [DecidableEq V] [Fintype Ω] [Fintype V] in
theorem local_insert (hf : F.Local T f) (p : Ω) : F.Local T (fun A => f (insert p A)) := by
  refine ⟨fun A => hf.1 _,fun A B h => hf.2 _ _ fun q hq => ?_⟩
  rw [mem_insert,mem_insert,h q hq]

theorem read_ignore (hx : x ∈ S) :
    F.read w Q t S k f = F.read w Q t S k (fun A => f (F.ignoreAt x A)) := by
  refine sum_congr rfl fun A ha => ?_
  dsimp only
  rw [F.ignoreAt_eq ha (fun h => (mem_sdiff.mp h).2 hx)]

end Mott.Catalogue

