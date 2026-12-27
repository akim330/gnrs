import Proofs.Combinatorics.GNRSCylinderProjection
import Proofs.Combinatorics.GNRSRoundBand
import Mathlib.Data.List.Flatten

/-!
# Cyclic lists of connected grid cells

Choose contact edges around a row and a simple path inside each
cell between its two contacts. Concatenate the paths in column
order. Their vertices will be the actual perimeter, including
vertices other than the eventual radial contacts.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set List

variable {V : Type*} {n p d : ℕ} {G H : SimpleGraph V} {D K S C : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}

namespace Boundary

lemma next_unique (a : Boundary.Next i j) (b : Boundary.Next i k) : j = k := by
  unfold Boundary.Next at *
  omega

lemma prev_unique (a : Boundary.Next i k) (b : Boundary.Next j k) : i = j := by
  unfold Boundary.Next at *
  omega

lemma roll (hn : 4 ≤ n) (a : Boundary.Next i j) : Disc.Next (finRange n) i j := by
  have plain {i j : Fin n} (e : i.val + 1 = j.val) : Disc.Next (finRange n) i j := by
    let u : Fin (finRange n).length := ⟨i.val,by simp⟩
    let v : Fin (finRange n).length := ⟨j.val,by simp⟩
    simpa [u,v] using Disc.Next.get (finRange n) u v e
  rcases a with e|⟨last,first⟩
  · exact plain e
  obtain ⟨k,h⟩ := Disc.Next.out (L := finRange n) (by simp; omega) (mem_finRange i)
  suffices k = j from this ▸ h
  by_contra ne
  let t : Fin n := ⟨k.val-1,by omega⟩
  have eq : t.val = k.val-1 := rfl
  have old := h.pred (plain (i := t) (by omega)) ((List.pairwise_lt_finRange _).imp (fun h => ne_of_lt h))
  omega

end Boundary

/-- A row as a cyclic list of nonempty, internally simple paths. -/
structure Wheel (H : SimpleGraph V) (n : ℕ) where
  count : 4 ≤ n
  start : Fin n → V
  stop : Fin n → V
  block : Fin n → List V
  line : ∀ j, Line H (start j) (stop j) (block j)
  join : ∀ i j, Boundary.Next i j → H.Adj (stop i) (start j)
  apart : ∀ i j, i ≠ j → Disjoint (nodes (block i)) (nodes (block j))

lemma flat_rotation {α : Type*} (t : α → List V) {A B : List α} (w : A ~r B) :
    A.flatMap t ~r B.flatMap t := by
  obtain ⟨n,h,rfl⟩ := List.isRotated_iff_mod.mp w
  rw [List.rotate_eq_drop_append_take h,List.flatMap_append]
  have q := List.isRotated_append (l := (A.take n).flatMap t) (l' := (A.drop n).flatMap t)
  rwa [← List.flatMap_append,List.take_append_drop] at q

namespace Wheel

variable (W : Wheel H n)

def rim := (finRange n).flatMap W.block

lemma neat : W.rim.Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => (W.line i).nd,?_⟩
  exact (List.pairwise_lt_finRange _).imp fun {i j} lt _ m r =>
    Set.disjoint_left.mp (W.apart i j lt.ne) m r

lemma listed : x ∈ W.rim ↔ ∃ j, x ∈ W.block j := by simp [rim]

lemma sub (i) : nodes (W.block i) ⊆ nodes W.rim :=
  fun _ m => W.listed.mpr ⟨i,m⟩

lemma seam (h : Boundary.Next i j) :
    Disc.Next W.rim (W.stop i) (W.start j) := by
  obtain ⟨t,r⟩ := Boundary.roll W.count h
  have q := flat_rotation W.block r
  obtain ⟨l,a⟩ := (W.line i).last
  obtain ⟨v,b⟩ := (W.line j).first
  apply Disc.Next.rotate _ q.symm
  simp only [List.flatMap_cons,a,b,List.append_assoc,List.cons_append,List.nil_append]
  exact Disc.Next.open_arc _ _ _ _

lemma within (h : Step (W.block i) x y) : Disc.Next W.rim x y := by
  obtain ⟨l,r,e⟩ := List.append_of_mem (mem_finRange i)
  unfold rim
  rw [e,List.flatMap_append,List.flatMap_cons]
  exact ((h.append_left _).append_right _).next

lemma sites (g : Fin n → V) (h : ∀ j, g j ∈ W.block j) : List.ofFn g <+ W.rim := by
  have r := List.Sublist.flatMap_right (List.finRange n) (f := fun j => [g j])
    (g := W.block) (fun j _ => List.singleton_sublist.mpr (h j))
  have e (L : List (Fin n)) : L.flatMap (fun j => [g j]) = L.map g := by
    induction L with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  simpa only [rim,e,List.ofFn_eq_map] using r

theorem circuit : Round.Circuit H W.rim := by
  refine ⟨W.neat,?_,?_⟩
  · have b := (W.sites W.start (fun j => (W.line j).start)).length_le
    rw [List.length_ofFn] at b
    exact le_trans (by decide : 3 ≤ 4) (W.count.trans b)
  intro x y h
  obtain ⟨i,u⟩ := W.listed.mp h.left
  by_cases eq : x = W.stop i
  · subst x
    obtain ⟨_,j,_,_,e,_⟩ := Boundary.consecutive W.count i
    rw [h.succ (W.seam e) W.neat]
    exact W.join _ _ e
  obtain ⟨z,l⟩ := Step.out u (W.line i).last eq
  rw [h.succ (W.within l) W.neat]
  exact l.rel (W.line i).chain


#print axioms rim
#print axioms neat
#print axioms listed
#print axioms sub
#print axioms seam
#print axioms within
#print axioms sites
#print axioms circuit

end Wheel
#print axioms Wheel
#print axioms Boundary.roll
#print axioms Boundary.next_unique
#print axioms Boundary.prev_unique
#print axioms flat_rotation
end GNRS.Flat
