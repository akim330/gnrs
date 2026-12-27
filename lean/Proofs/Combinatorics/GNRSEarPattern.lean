import Proofs.Combinatorics.GNRSEarSplit

/-!
# Certifying crooked transactions directly from cyclic words

The two cuts are made immediately before s and t. Orient each chord
from the half-open arc [s,t) to [t,s). A marked point on each open
side of every chord is exactly the nonperipheral condition.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V I : Type*} {G : SimpleGraph V} {S X Y : Set V} {L P Q : List V}
  {a b x y s t : V} {n : ℕ}

lemma Subcycle.subset (h : Subcycle P L) : P ⊆ L := by
  obtain ⟨Q,r,q⟩ := h
  exact fun _ u => q.subset (r.mem_iff.mp u)

lemma Subcycle.shorter (h : Subcycle P L) (sub : Q <+ P) : Subcycle Q L := by
  obtain ⟨R,r,k⟩ := h
  obtain ⟨U,o,w⟩ := (show Subcycle Q R from (Subcycle.rotated ⟨_,List.IsRotated.refl _,sub⟩ r))
  exact ⟨U,o,w.trans k⟩

lemma Subcycle.shift (h : Subcycle P L) (e : P ~r Q) : Subcycle Q L := by
  obtain ⟨R,r,k⟩ := h
  exact ⟨R,e.symm.trans r,k⟩

lemma Subcycle.turn (h : Subcycle [a,x,b,y] L) : Subcycle [x,b,y,a] L :=
  h.shift (List.isRotated_append (l := [a]) (l' := [x,b,y]))

lemma Subcycle.front (h : Subcycle [a,x,b,y] L) : Subcycle [a,x,b] L :=
  h.shorter (by simp)

/-- Half-open arc beginning at s, including s and omitting t. -/
def Forward (L : List V) (s t x : V) : Prop :=
  x = s ∨ Subcycle [s,x,t] L

/-- Some point of the used set X occurs strictly between a and b. -/
def Visible (L : List V) (X : Set V) (a b : V) : Prop :=
  ∃ z ∈ X, Subcycle [a,z,b] L

lemma Visible.mono (h : Visible L X a b) (sub : X ⊆ Y) : Visible L Y a b := by
  obtain ⟨z,xz,o⟩ := h
  exact ⟨z,sub xz,o⟩

lemma positions_split {s t i j : Fin L.length} (nd : L.Nodup) (st : s ≠ t)
    (u : Forward L (L.get s) (L.get t) (L.get i))
    (v : Forward L (L.get t) (L.get s) (L.get j)) :
    Bend.Split s t i j := by
  rw [Forward,nd.get_inj_iff,subcycle_indices nd] at u v
  unfold Bend.Split Bend.Through
  unfold Bend.Between at *
  omega

lemma Visible.position {i j : Fin L.length} (h : Visible L X (L.get i) (L.get j))
    (nd : L.Nodup) : ∃ k, L.get k ∈ X ∧ Bend.Between i k j := by
  obtain ⟨z,hz,o⟩ := h
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (o.subset (by simp : z ∈ [_,z,_]))
  exact ⟨k,hz,(subcycle_indices nd).mp o⟩

theorem pattern [Fintype I] (nd : L.Nodup) (hs : s ∈ L) (ht : t ∈ L) (st : s ≠ t)
    (a b : I → V) (U : I → Set V)
    (path : ∀ i, Thread G S (nodes L) (a i) (b i) (U i))
    (apart : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (left : ∀ i, Forward L s t (a i)) (right : ∀ i, Forward L t s (b i))
    (inside : ∀ i, Visible L (⋃ i, U i) (a i) (b i))
    (outside : ∀ i, Visible L (⋃ i, U i) (b i) (a i)) :
    Crooked G S L.get (Fintype.card I) := by
  obtain ⟨u,rfl⟩ := List.mem_iff_get.mp hs
  obtain ⟨v,rfl⟩ := List.mem_iff_get.mp ht
  choose α p using fun i => List.mem_iff_get.mp (mem_nodes.mp (path i).first)
  choose β q using fun i => List.mem_iff_get.mp (mem_nodes.mp (path i).last)
  have r : Draft G S L.get α β U := by
    refine ⟨?_,?_,apart⟩
    · intro i e
      exact (path i).ne (by rw [← p i,← q i,e])
    intro i
    have t := path i
    rw [nodes_range,← p i,← q i] at t
    exact t.route nd.injective_get
  apply r.crooked (s := u) (t := v)
  · intro i
    apply positions_split nd (fun e => st (congrArg _ e))
    · rw [p]; exact left i
    rw [q]; exact right i
  · intro i
    exact Visible.position (by rw [p,q]; exact inside i) nd
  intro i
  exact Visible.position (by rw [p,q]; exact outside i) nd

#print axioms Subcycle.subset
#print axioms Subcycle.shorter
#print axioms Subcycle.shift
#print axioms Subcycle.turn
#print axioms Subcycle.front
#print axioms Forward
#print axioms Visible
#print axioms Visible.mono
#print axioms positions_split
#print axioms Visible.position
#print axioms pattern
end GNRS.Ear
