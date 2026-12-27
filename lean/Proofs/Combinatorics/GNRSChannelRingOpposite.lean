import Proofs.Combinatorics.GNRSRoundContacts

/-!
# Two sectors with disjoint rims occupy disjoint parts of the annulus

A connected circuit missing a sheet boundary is entirely on
one side. Each sector reaches the outer circuit in its own rim.
Thus neither of two disjoint sector rims can enter the other
sheet. A common interior vertex would then propagate to every
vertex of the ambient connected support, including those rims.
-/

namespace GNRS.Round.Sheet
open SimpleGraph Set Disc List Depth.Strip

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Column.Rotation G}
  {S : Set V} {L M N O : List V}

/-- A boundary missing the other boundary and containing a point
outside the corresponding sheet stays outside that whole sheet. -/
theorem rim_avoids (E : Sheet D S M) (F : Sheet D S N)
    (dis : Disjoint (nodes M) (nodes N)) (m : (nodes M \ F.face).Nonempty) :
    Disjoint (nodes M) F.face := by
  obtain ⟨x,p,q⟩ := m
  apply Set.disjoint_left.mpr
  intro y n
  refine propagate (P := fun z => z ∉ F.face) E.circuit.connected p q ?_ n
  intro u t v h e off inside
  exact off (F.interior (E.inside t)
    (F.off_edge inside (Set.disjoint_left.mp dis h) e.symm).symm)

/-- Two sheets whose boundaries stay out of each other cannot
share an interior component. -/
theorem disjoint_of_rims (E : Sheet D S M) (F : Sheet D S N)
    (left : Disjoint (nodes M) F.face) (right : Disjoint (nodes N) E.face) :
    Disjoint E.face F.face := by
  apply Set.disjoint_left.mpr
  intro z m n
  obtain ⟨x,p⟩ := Disc.inhabited E.circuit.connected
  have h : x ∈ E.face ∩ F.face := by
    refine propagate (P := fun u => u ∈ E.face ∩ F.face) E.conn m.1 ⟨m,n⟩ ?_ (E.inside p)
    rintro u _ v t e ⟨l,r⟩
    exact ⟨E.interior t (E.off_edge l (Set.disjoint_right.mp left r) e).symm,
      F.interior t (F.off_edge r (Set.disjoint_right.mp right l) e).symm⟩
  exact Set.disjoint_left.mp left p h.2

namespace Cuts

variable {C : Sheet D S L} {H : Sheet D S O}
  {a b c d e f g h : V} {U W X Y P Q A B I J R T : List V}

/-- In an actual split, disjointness of the two chosen sector
rims is enough. No connectivity hypothesis on their intersection
or their complements is necessary. -/
theorem opposite (r : C.Cuts H a b c d U W X Y P Q)
    (t : C.Cuts H e f g h A B I J R T)
    (s : C.Split H r.sheet r.flip.sheet) (u : C.Split H t.sheet t.flip.sheet)
    (off : Disjoint (nodes (four a U b Q d X.reverse c P.reverse))
      (nodes (four e A f T h I.reverse g R.reverse))) :
    Disjoint r.sheet.face t.sheet.face := by
  refine r.sheet.disjoint_of_rims t.sheet (r.sheet.rim_avoids t.sheet off ?_)
    (t.sheet.rim_avoids r.sheet off.symm ?_)
  · have first : a ∈ nodes (four a U b Q d X.reverse c P.reverse) :=
      List.mem_cons_self
    exact ⟨a,first,fun m => Set.disjoint_left.mp off first
      (u.outer.subset (show a ∈ t.sheet.face ∩ nodes L from ⟨m,r.top⟩)).1⟩
  have first : e ∈ nodes (four e A f T h I.reverse g R.reverse) :=
    List.mem_cons_self
  exact ⟨e,first,fun m => Set.disjoint_left.mp off
    (s.outer.subset (show e ∈ r.sheet.face ∩ nodes L from ⟨m,t.top⟩)).1 first⟩

#print axioms opposite
end Cuts
#print axioms rim_avoids
#print axioms disjoint_of_rims

end GNRS.Round.Sheet
