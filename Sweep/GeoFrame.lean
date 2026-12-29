module

public import Sweep.GeoLift

/-! # Realizing the certificate word in a cubic neighborhood -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512


variable {S : Type} [AddCommGroup S] {A : S → Finset S}

/-- A local chart of radius nine in the physical graph. -/
structure Frame (A : S → Finset S) where
  emb : Lift →+ S
  faithful : ∀ {x y}, Small 9 x → Small 9 y → emb x = emb y → x = y
  image : ∀ x y, y ∈ A x ↔ ∃ d, y = x + emb (vec d)

def Frame.change (F : Frame A) (d : Dir) : Frame A where
  emb := F.emb.comp (rotation d)
  faithful hx hy h := rotation_injective d
    (F.faithful (small_rotation d hx) (small_rotation d hy) h)
  image x y := by
    rw [F.image]
    refine ⟨?_,?_⟩
    · rintro ⟨u,rfl⟩
      exact ⟨permute d u,by rw [AddMonoidHom.comp_apply,rotation_vec]⟩
    rintro ⟨u,he⟩
    obtain ⟨t,rfl⟩ := permute_onto d u
    exact ⟨t,by rwa [AddMonoidHom.comp_apply,rotation_vec] at he⟩

def Frame.atDir (F : Frame A) (x : S) (d : Dir) := x + F.emb (vec d)
def Frame.prior (F : Frame A) (x : S) (d : Dir) := x - F.emb (vec d)

theorem Frame.range [DecidableEq S] (F : Frame A) (x : S) : univ.image (F.atDir x) = A x := by
  ext y
  simp [atDir,F.image,eq_comm]

theorem Frame.injective (F : Frame A) (x : S) : Function.Injective (F.atDir x) := by
  intro d e h
  exact vec_injective (F.faithful ((small_vec d).mono (by decide))
    ((small_vec e).mono (by decide)) (add_left_cancel h))

theorem Frame.backwards [DecidableEq S] (F : Frame A) (x : S) : univ.image (F.prior x) = A x := by
  ext y
  simp only [mem_image,mem_univ,true_and,F.image]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨invDir u,by rw [vec_neg,map_neg,prior,sub_eq_add_neg]⟩
  rintro ⟨u,rfl⟩
  exact ⟨invDir u,by rw [prior,vec_neg,map_neg,sub_neg_eq_add]⟩

theorem Frame.local_adj (F : Frame A) (x : S) {u v : Lift} (hu : Small 8 u) (hv : Small 8 v) :
    nextTo (label u) (label v) = true ↔ x + F.emb v ∈ A (x + F.emb u) := by
  rw [F.image,neighbor_label hu hv]
  refine exists_congr fun d => ?_
  rw [add_assoc,← map_add,add_right_inj]
  exact ⟨congrArg _,F.faithful (hv.mono (by decide)) (hu.add (small_vec _))⟩

theorem Frame.local_eq (F : Frame A) (x : S) {u v : Lift} (hu : Small 9 u) (hv : Small 9 v) :
    label u = label v ↔ x + F.emb u = x + F.emb v := by
  rw [label_inj hu hv,add_right_inj]
  exact ⟨congrArg _,F.faithful hu hv⟩

def trace (u : Lift) : List Dir → List Lift
  | [] => []
  | d :: w => (u + vec d) :: trace (u + vec d) w

theorem trace_small {w : List Dir} {b : ℤ} {x y : Lift} (hx : Small b x)
    (hy : y ∈ trace x w) : Small (b + w.length) y := by
  induction w generalizing x b with
  | nil => simp [trace] at hy
  | cons d w ih =>
    have he := hx.add (small_vec d)
    rcases List.mem_cons.mp hy with h|h
    · exact h.symm ▸ he.mono (by simp)
    exact (ih he h).mono (by simp; omega)

theorem scan_map {w : List Dir} {b : ℤ} {x : Lift} (hx : Small b x)
    (hw : b + w.length ≤ 8) : scan (label x) w = (trace x w).map label := by
  induction w generalizing b x with
  | nil => rfl
  | cons d w ih =>
    simp only [List.length_cons, Nat.cast_add,Nat.cast_one] at hw
    rw [scan,trace,← label_add (hx.mono (by omega)), ih (hx.add (small_vec _)) (by omega)]
    rfl

def trail (F : Frame A) (x : S) : List Dir → List S
  | [] => []
  | d :: w => F.atDir x d :: trail F (F.atDir x d) w

theorem trail_map (F : Frame A) (x : S) (u : Lift) (w : List Dir) :
    trail F (x+F.emb u) w = (trace u w).map fun v => x + F.emb v := by
  induction w generalizing u with
  | nil => rfl
  | cons d w ih =>
    rw [trail,trace,List.map_cons,Frame.atDir,add_assoc,← map_add,ih]

theorem trail_take (F : Frame A) (x : S) (w : List Dir) (m : ℕ) :
    (trail F x w).take m = trail F x (w.take m) := by
  induction w generalizing x m with
  | nil => simp [trail]
  | cons d w ih =>
    cases m with
    | zero => simp [trail]
    | succ m => rw [trail,List.take_succ_cons,List.take_succ_cons,trail,ih]

theorem trail_change (F : Frame A) (x : S) (d : Dir) (w : List Dir) :
    trail (F.change d) x (w.map (permute d)) = trail F x w := by
  induction w generalizing x with
  | nil => rfl
  | cons u w ih =>
    have he : (F.change d).atDir x (permute d u) = F.atDir x u := by
      simp [Frame.atDir,Frame.change,rotation_vec]
    rw [List.map_cons,trail,he,ih,trail]

theorem trail_advance (F : Frame A) (x : S) (d : Dir) (w : List Dir) :
    trail (F.change d) (F.prior x d) (advance d w) = (x :: trail F x w).take 7 := by
  have hh : rotation d (vec 0) = vec d := by simpa [permute_self] using rotation_vec d d
  have he : (F.change d).atDir (F.prior x d) 0 = x := by
    simp [Frame.atDir,Frame.change,Frame.prior,hh]
  rw [advance,trail,he,trail_change,List.take_succ_cons,trail_take]

end Sweep.Geo
