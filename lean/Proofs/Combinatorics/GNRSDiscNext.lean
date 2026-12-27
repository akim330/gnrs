import Proofs.Combinatorics.GNRSDiscPatch

/-!
# Cyclic successors of rim and face lists

Mathlib's List.isRotated_next_eq gives uniqueness of the successor
for a simple cyclic listing. We use a relation for the endpoints
so the list can also be mapped between different vertex universes.
-/

noncomputable section
namespace GNRS.Disc.Next
open List

variable {V W : Type*} {L M : List V} {x y z : V} {u v : W}

lemma left (h : Next L x y) : x ∈ L := by
  obtain ⟨_,e⟩ := h
  exact e.mem_iff.mpr (by simp)

lemma right (h : Next L x y) : y ∈ L := by
  obtain ⟨_,e⟩ := h
  exact e.mem_iff.mpr (by simp)

lemma ne (h : Next L x y) (nd : L.Nodup) : x ≠ y := by
  obtain ⟨_,e⟩ := h
  exact fun eq => (List.nodup_cons.mp (e.nodup_iff.mp nd)).1 (by simp [eq])

lemma rotate (h : Next L x y) (e : L ~r M) : Next M x y := by
  obtain ⟨U,t⟩ := h
  exact ⟨U,e.symm.trans t⟩

lemma reverse (h : Next L x y) : Next L.reverse y x := by
  obtain ⟨U,t⟩ := h
  have r := t.reverse
  simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at r
  exact (open_arc U.reverse [] y x).rotate r.symm

lemma eq_next [DecidableEq V] (h : Next L x y) (nd : L.Nodup) :
    L.next x h.left = y := by
  obtain ⟨_,e⟩ := h
  rw [List.isRotated_next_eq e nd]
  simp

lemma succ (h : Next L x y) (g : Next L x z) (nd : L.Nodup) : y = z := by
  classical
  exact (h.eq_next nd).symm.trans (g.eq_next nd)

lemma pred (h : Next L y x) (g : Next L z x) (nd : L.Nodup) : y = z :=
  h.reverse.succ g.reverse (List.nodup_reverse.mpr nd)

lemma asymm (h : Next L x y) (nd : L.Nodup) (long : 3 ≤ L.length) : ¬ Next L y x := by
  obtain ⟨U,e⟩ := h
  rw [e.perm.length_eq] at long
  cases U with
  | nil => simp at long
  | cons z T =>
    intro g
    have n := e.nodup_iff.mp nd
    have back := g.rotate e
    have eq := back.succ (open_arc [x] T y z) n
    exact (List.nodup_cons.mp n).1 (by simp [eq])

lemma out (long : 2 ≤ L.length) (hx : x ∈ L) : ∃ y, Next L x y := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
  have e : (l ++ x :: r) ~r (x :: (r ++ l)) := List.isRotated_append
  rw [e.perm.length_eq] at long
  generalize r ++ l = T at long e
  cases T with
  | nil => simp at long
  | cons y t => exact ⟨y,t,e⟩

lemma incoming (long : 2 ≤ L.length) (hx : x ∈ L) : ∃ y, Next L y x := by
  obtain ⟨y,h⟩ := out (L := L.reverse) (by simpa) (List.mem_reverse.mpr hx)
  exact ⟨y,by simpa using h.reverse⟩

lemma map (h : Next L x y) (f : V → W) : Next (L.map f) (f x) (f y) := by
  obtain ⟨T,e⟩ := h
  exact ⟨T.map f,e.map f⟩

lemma of_map {f : V → W} (h : Next (L.map f) u v) :
    ∃ x y, Next L x y ∧ f x = u ∧ f y = v := by
  obtain ⟨T,n,e⟩ := h
  rw [← List.map_rotate] at e
  generalize k : L.rotate n = R at e
  match R with
  | [] | [_] => simp at e
  | x :: y :: t =>
    simp only [List.map_cons,List.cons.injEq] at e
    exact ⟨x,y,⟨t,n,k⟩,e.1,e.2.1⟩

lemma get (L : List V) (i j : Fin L.length) (h : i.val + 1 = j.val) :
    Next L (L.get i) (L.get j) := by
  have e : L = L.take i.val ++ L.get i :: L.get j :: L.drop (j.val + 1) := by
    have k := List.take_append_drop i.val L
    rw [List.drop_eq_getElem_cons i.isLt,h,List.drop_eq_getElem_cons j.isLt] at k
    exact k.symm
  exact (open_arc _ _ _ _).rotate (show (L.take i.val ++ L.get i :: L.get j ::
    L.drop (j.val + 1)) ~r L from ⟨0,(List.rotate_zero _).trans e.symm⟩)

#print axioms left
#print axioms right
#print axioms ne
#print axioms rotate
#print axioms reverse
#print axioms eq_next
#print axioms succ
#print axioms pred
#print axioms asymm
#print axioms out
#print axioms incoming
#print axioms map
#print axioms of_map
#print axioms get
end GNRS.Disc.Next
