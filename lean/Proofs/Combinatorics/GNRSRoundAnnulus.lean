module

public import Proofs.Combinatorics.GNRSRoundContacts
public import Proofs.Combinatorics.GNRSTilesTogether

/-!
# The full annulus between two consistently ordered circuits

Use the two actual sector patches to obtain the ordinary
surface model with two boundary components. Retain exact label
adjacencies as well as biconnectivity on the original vertices.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W U X Y : List V} {A B S T : Set V}

open Depth Depth.Strip List
namespace Sheet

variable {C : Sheet D S L} {H : Sheet D S O}

namespace Cuts
variable (r : C.Cuts H a b c d U W X Y P Q)
include r

/-- Realize the entire intervening graph simultaneously. -/
theorem ring (s : C.Split H r.sheet r.flip.sheet) (conn : Tiles.Biconnected G S) :
    Tiles.Ring (C.strip H) (C.zone H) L O ∧ Tiles.Biconnected (C.strip H) (C.zone H) := by
  obtain ⟨_,p⟩ := r.sheet.patch conn
  obtain ⟨F,q⟩ := r.flip.sheet.patch conn
  have q' : Patch r.flip.sheet.graph r.flip.sheet.face
      (four b W a P.reverse.reverse c Y.reverse d Q.reverse) F := by
    rw [List.reverse_reverse]
    exact q
  have len := C.circuit.long.trans_eq r.outer.perm.length_eq
  have size := H.circuit.long.trans_eq r.inner.perm.length_eq
  simp only [two,length_cons,length_append] at len size
  have u := (Tiles.Row.single p).close q' (r.meet s) (by omega)
    (by simp only [List.length_reverse]; omega)
  have v := (Tiles.Biconnected.single p).close q' (r.meet s)
  rw [List.reverse_reverse,s.tiles,s.union r.sep] at u v
  exact ⟨u.reorder (.inl r.outer.symm) (Tiles.Row.restore.trans (.inl r.inner.symm)),v⟩

end Cuts
end Sheet
end GNRS.Round
