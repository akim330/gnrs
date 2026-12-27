import Proofs.Combinatorics.GNRSGluingMarks
import Proofs.Combinatorics.GNRSTilesTurn
import Proofs.Combinatorics.GNRSRoundPatch
import Proofs.Combinatorics.GNRSTilesBridge

/-!
# Extending a strip across an annulus

One sector of an annulus is a row. Its near side is an arc of the outer
circuit and its far side is an arc of the inner circuit. A strip whose
end contains the near side can therefore be extended to the inner
circuit. The two ends are treated separately, so they may lie on two
different annuli. The two theorems at the end extend both ends at once,
for a planar strip and for a crosscap.
-/

noncomputable section
namespace GNRS.Tiles
open SimpleGraph List Disc Flat Flat.Channel Column Round Depth.Strip

section Lists
variable {V : Type*} {R L Z X : List V} {p q r s : V}

/-- Two marks in the interior of an arc cut it in three. -/
theorem Arc.split_two (nd : R.Nodup) (rot : R ~r L) (h : [p,q,r,s] <+ L) (a : Arc R p Z s) :
    ∃ X Y W, Z = X ++ q :: (Y ++ r :: W) := by
  have n := rot.nodup_iff.mp nd
  have mq : q ∈ Z := a.between nd rot (Sublist.trans (by simp) h)
  obtain ⟨X,T,rfl⟩ := append_of_mem mq
  have mr : r ∈ T := a.parts.2.between nd rot
    (Sublist.trans (Sublist.cons _ (Sublist.refl _)) h)
  obtain ⟨Y,W,rfl⟩ := append_of_mem mr
  exact ⟨X,Y,W,rfl⟩

/-- If the arc between the two marks is already known, it is the
middle part. -/
theorem Arc.split_known (nd : R.Nodup) (rot : R ~r L) (h : [p,q,r,s] <+ L)
    (a : Arc R p Z s) (b : Arc R q X r) :
    ∃ Y W, Z = Y ++ q :: (X ++ r :: W) := by
  obtain ⟨Y,X',W,rfl⟩ := a.split_two nd rot h
  rw [b.unique nd a.parts.2.parts.1]
  exact ⟨Y,W,rfl⟩

end Lists

section Sector
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Column.Rotation G}
  {a b c d : V} {L O U W X Y P Q : List V} {S T : Set V}
  {C : Sheet D S L} {H : Sheet D S O}

/-- The graph of one sector. -/
abbrev sectorTile (r : C.Cuts H a b c d U W X Y P Q) : SimpleGraph V :=
  tile r.sheet.graph r.sheet.face (four a U b Q d X.reverse c P.reverse)

/-- A sector as a row from the inner circuit to the outer circuit. -/
theorem sector_row (r : C.Cuts H a b c d U W X Y P Q) (two : Biconnected G S) :
    Row (sectorTile r) r.sheet.face c X d Q.reverse b U.reverse a P := by
  obtain ⟨F,p⟩ := r.sheet.patch two
  have s := Row.single p
  apply Row.turn_sector
  simpa using s

/-- A set reaching the closed disk only on its rim meets the sector
only in the near side. -/
theorem sector_meet (r : C.Cuts H a b c d U W X Y P Q)
    (s : C.Split H r.sheet r.flip.sheet) (only : C.face ∩ T ⊆ nodes L)
    (sub : nodes (Depth.segment a U b) ⊆ T) :
    r.sheet.face ∩ T = nodes (Depth.segment a U b) := by
  have o := sector_outer r s
  apply Set.Subset.antisymm
  · rintro x ⟨m,t⟩
    exact o.subset ⟨m,only ⟨Sheet.arrows_sub _ _ s.sub m,t⟩⟩
  exact fun x m => ⟨(o.symm.subset m).1,sub m⟩

end Sector

section Extend
variable {V : Type*} [Fintype V] {G G' H : SimpleGraph V} {D : Column.Rotation G}
  {D' : Column.Rotation G'} {S S' T : Set V} {a b c d a' b' c' d' : V}
  {L O U W X Y P Q L' O' U' W' X' Y' P' Q' M N : List V}
  {C : Sheet D S L} {E : Sheet D S O} {C' : Sheet D' S' L'} {E' : Sheet D' S' O'}

/-- Both ends of a planar strip are extended. The strip meets the outer
circuits in the arcs U and U', both read forwards. -/
theorem extend_planar (r : C.Cuts E a b c d U W X Y P Q) (two : Biconnected G S)
    (r' : C'.Cuts E' a' b' c' d' U' W' X' Y' P' Q') (two' : Biconnected G' S')
    (strip : Row H T a U b M a' U' b' N)
    (one : r.sheet.face ∩ T = nodes (Depth.segment a U b))
    (next : r'.sheet.face ∩ T = nodes (Depth.segment a' U' b'))
    (sep : Disjoint r.sheet.face r'.sheet.face) :
    Row (sectorTile r ⊔ H ⊔ sectorTile r') (r.sheet.face ∪ T ∪ r'.sheet.face)
      c X d (Row.rail Q.reverse b M a' P') c' X' d' (Row.rail Q'.reverse b' N a P) :=
  Row.bridge (sector_row r two) strip (sector_row r' two') one
    (by rw [Set.inter_comm]; exact next) sep

/-- Both ends of a crosscap are extended. The strip now meets the
second circuit in an arc read backwards. -/
theorem extend_twisted (r : C.Cuts E a b c d U W X Y P Q) (two : Biconnected G S)
    (r' : C'.Cuts E' a' b' c' d' U' W' X' Y' P' Q') (two' : Biconnected G' S')
    (strip : Row H T a U b M b' U'.reverse a' N)
    (one : r.sheet.face ∩ T = nodes (Depth.segment a U b))
    (next : r'.sheet.face ∩ T = nodes (Depth.segment a' U' b'))
    (sep : Disjoint r.sheet.face r'.sheet.face) :
    Row (sectorTile r ⊔ H ⊔ sectorTile r') (r.sheet.face ∪ T ∪ r'.sheet.face)
      c X d (Row.rail Q.reverse b M b' Q') d' X'.reverse c' (Row.rail P'.reverse a' N a P) := by
  have h := Row.twisted (sector_row r two) strip (sector_row r' two') one
    (by rw [Set.inter_comm]; exact next) sep
  simpa using h

end Extend

#print axioms Arc.split_two
#print axioms Arc.split_known
#print axioms sector_row
#print axioms sector_meet
#print axioms extend_planar
#print axioms extend_twisted
end GNRS.Tiles
