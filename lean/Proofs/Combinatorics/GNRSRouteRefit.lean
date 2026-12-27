import Proofs.Combinatorics.GNRSRouteShift

/-!
# The same middles after changing the arms

Restore each chord with the union of its old middle and the new arms
of its labels. This preserves the exact downward closure. In particular
a minimum packing stays minimum throughout the rerouting operation.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route.Initial
open SimpleGraph Disc Bend Set Mark

variable {V : Type*} {n : ℕ} {G H : SimpleGraph V} {f : Fin n → V}
  {M : Family n} {U : Boxes V n} {I : Set V} {r : Mark M → V}
  {p q : Chord n} {x : V} {i : Mark M}

variable (Q : Placement H f M U r)

/-- Original labels, new arms. -/
def refit (p : Chord n) : Box V :=
  ⟨(U p).core ∪ {x | ∃ i : Mark M, owner i = p ∧ x ∈ nodes (Q.arm i).path},(U p).core⟩

lemma restored (A : Initial H f M U r) (w : Packing G H f M U)
    (m : Matching M) (hp : p ∈ M) : Carries G H f (imageChord Q p) (refit Q p) := by
  refine ⟨Set.subset_union_left,(w.holds _ hp).conn,?_⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  let i : Mark M := ⟨b,p,hp,hb⟩
  have eq := owns i m hp hb
  have place := A.place i
  rw [eq] at place
  change Hook H (f (portAt Q i)) _
  rw [at_mark Q i,Q.foot_eq i]
  exact ⟨_,place,Via.along (Q.arm i).line.conn
    (fun _ h => .inr ⟨i,eq,h⟩) (Q.arm i).line.finish (Q.arm i).line.start⟩

/-- A visit of an arm to an old core identifies its owner. -/
lemma contact (A : Initial H f M U r) (w : Packing G H f M U)
    (hp : p ∈ M) (hx : x ∈ (U p).core) (v : x ∈ nodes (Q.arm i).path) :
    owner i = p := by
  have e := (Q.arm i).clean x v ⟨p,hp,hx⟩
  by_contra ne
  exact Set.disjoint_left.mp (w.apart _ (mem i) _ hp ne)
    ((w.holds _ (mem i)).inside (A.place i)) ((w.holds _ hp).inside (e ▸ hx))

lemma unique (A : Initial H f M U r) (w : Packing G H f M U)
    (hp : p ∈ M) (hq : q ∈ M) (u : x ∈ (refit Q p).body)
    (v : x ∈ (refit Q q).body) : p = q := by
  rcases u with a | ⟨i,rfl,a⟩ <;> rcases v with b | ⟨j,rfl,b⟩
  · by_contra ne
    exact Set.disjoint_left.mp (w.apart _ hp _ hq ne)
      ((w.holds _ hp).inside a) ((w.holds _ hq).inside b)
  · exact (contact Q A w hp a b).symm
  · exact contact Q A w hq b a
  by_cases e : i = j
  · rw [e]
  exact (Set.disjoint_left.mp (Q.apart i j e) a b).elim

def assigned := push Q (refit Q)

lemma assigned_eq (m : Matching M) (hp : p ∈ M) :
    assigned Q (imageChord Q p) = refit Q p :=
  push_apply Q _ m hp

lemma repack (A : Initial H f M U r) (w : Packing G H f M U)
    (m : Matching M) : Packing G H f (newFamily Q) (assigned Q) := by
  constructor
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    rw [assigned_eq Q m hp]
    exact restored Q A w m hp
  intro a ha b hb ne
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
  rw [assigned_eq Q m hp,assigned_eq Q m hq]
  exact Set.disjoint_left.mpr fun _ a b =>
    ne (congrArg (imageChord Q) (unique Q A w hp hq a b))

lemma lower_eq (m : Matching M) :
    lower (newFamily Q) (assigned Q) = lower M U := by
  ext C
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    rw [assigned_eq Q m hp] at h
    exact ⟨p,hp,h⟩
  rintro ⟨p,hp,s⟩
  refine ⟨_,belongs Q hp,?_⟩
  rw [assigned_eq Q m hp]
  exact s

/-- After an arbitrary sequence of slides, minimality holds for
the new chord family in the original optimization problem. -/
theorem tight (A : Initial H f M U r) (w : Tight G H f M U)
    (b : Band G H I f) (t : Rack.Moves A.paths Q) (nonempty : 0 < M.card) :
    Tight G H f (newFamily Q) (assigned Q) := by
  have m := w.crooked.toMatching
  refine ⟨repack Q A w.toPacking m,shifted Q A w.toPacking w.crooked b t nonempty,?_⟩
  rw [new_size Q m,lower_eq Q m]
  exact w.least


#print axioms refit
#print axioms restored
#print axioms contact
#print axioms unique
#print axioms assigned
#print axioms assigned_eq
#print axioms repack
#print axioms lower_eq
#print axioms tight

end GNRS.Route.Initial
