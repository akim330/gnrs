import Proofs.Combinatorics.GNRSRouteRefit

/-!
# Two independent contacts from unmarked ports

An extra arm may have length zero. Its end in the middle is its
only contact with all the restored reserves together. We can use
this in a new packing without reusing any old arm vertices.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set Mark

variable {V : Type*} {n : ℕ} {G H : SimpleGraph V} {f : Fin n → V}
  {M : Family n} {U : Boxes V n} {I : Set V} {r : Mark M → V}
  {p q : Chord n} {x y : V} {a b : Fin n}

/-- Private route from an unused rim point to a specified core.
The last point is the only intersection with all old reserves. -/
structure Tap (H : SimpleGraph V) (f : Fin n → V) (M : Family n)
    (U : Boxes V n) (p : Chord n) (a : Fin n) (x : V) (L : Set V) : Prop where
  member : p ∈ M
  unused : ¬ Marked M a
  place : x ∈ (U p).core
  conn : (H.induce L).Connected
  start : f a ∈ L
  hit : x ∈ L
  only : ∀ q ∈ M, ∀ z ∈ L, z ∈ (U q).body → z = x

namespace Initial

variable {Q : Placement H f M U r}

/-- The labels of the renewed matching are exactly the feet of
the old arms after the moves. -/
lemma to_tap (m : Matching M) (A : Arm H (Set.range f) (targets M U) x)
    (hx : x ∈ targets M U) (free : nodes A.path ⊆ Q.free) :
    ∃ p a, Tap H f (newFamily Q) (assigned Q) p a x (nodes A.path) := by
  obtain ⟨p,hp,t⟩ := hx
  obtain ⟨a,e⟩ := A.source
  have left : f a ∈ nodes A.path := by rw [e]; exact A.line.finish
  refine ⟨imageChord Q p,a,belongs Q hp,?_,?_,A.line.conn,left,A.line.start,?_⟩
  · intro bad
    obtain ⟨i,rfl⟩ := used Q bad
    exact free left i (Q.foot_mem i)
  · rw [assigned_eq Q m hp]
    exact t
  intro b hb z hz h
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
  rw [assigned_eq Q m hq] at h
  rcases h with v|⟨i,_,v⟩
  · exact A.clean z hz ⟨q,hq,v⟩
  exact (free hz i v).elim


/-- Both available arms miss every restored hook, including the
contact of the hook with the core. This distinction is necessary
when a new path has length zero. -/
lemma bypass (m : Matching M) {L R : Set V} (e : L ⊆ Q.free) (d : R ⊆ Q.free)
    (q) (hq : q ∈ newFamily Q) (a) (ha : a ∈ q) (A : Initial H f M U r) :
    ∃ z ∈ (assigned Q q).core, Via H ((assigned Q q).body \ (L ∪ R)) (f a) z := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  let i : Mark M := ⟨b,p,hp,hb⟩
  have eq := owns i m hp hb
  have place := A.place i
  rw [eq] at place
  rw [assigned_eq Q m hp]
  change ∃ z ∈ (U p).core, Via H _ (f (portAt Q i)) z
  rw [at_mark Q i,Q.foot_eq i]
  refine ⟨_,place,Via.along (Q.arm i).line.conn ?_
    (Q.arm i).line.finish (Q.arm i).line.start⟩
  intro z hz
  refine ⟨.inr ⟨i,eq,hz⟩,?_⟩
  rintro (h|h)
  · exact e h i hz
  exact d h i hz

end Initial

/-- Original endpoints can still reach the middle without touching
any of the newly reserved vertices. -/
def Avoids (H : SimpleGraph V) (f : Fin n → V) (M : Family n)
    (U : Boxes V n) (F : Set V) : Prop :=
  ∀ q ∈ M, ∀ a ∈ q, ∃ z ∈ (U q).core, Via H ((U q).body \ F) (f a) z

/-- The packing may be repositioned, with the old cores unchanged,
to expose two independent entries to those cores. -/
theorem Tight.expose (w : Tight G H f M U) (s : Band G H I f) (pos : 0 < M.card)
    (h : Strong H (Set.range f) (targets M U) (2*M.card+2)) :
    ∃ N W, Tight G H f N W ∧ N.card = M.card ∧
      ∃ p q a b x y L R, Tap H f N W p a x L ∧ Tap H f N W q b y R ∧ Disjoint L R ∧
        Avoids H f N W (L ∪ R) := by
  obtain ⟨r,⟨A⟩⟩ := w.initialize w.crooked s
  have m := w.crooked.toMatching
  have need := count m
  obtain ⟨Q,t,x,hx,y,hy,B,C,e,d,sep⟩ := A.paths.twice
    (fun X Y c a b => (Nat.add_le_add_right need 2).trans (h X Y c a b))
  obtain ⟨p,a,u⟩ := Initial.to_tap m B hx e
  obtain ⟨q,b,v⟩ := Initial.to_tap m C hy d
  exact ⟨_,_,Initial.tight Q A w s t pos,Initial.new_size Q m,
    p,q,a,b,x,y,_,_,u,v,sep,fun j k a b => Initial.bypass m e d j k a b A⟩


#print axioms Tap
#print axioms Initial.to_tap
#print axioms Initial.bypass
#print axioms Avoids
#print axioms Tight.expose

end GNRS.Route
