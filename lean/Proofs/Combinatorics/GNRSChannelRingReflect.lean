import Proofs.Combinatorics.GNRSTilesRow

/-!
# Reflecting an entire tile

Reverse every face list when reversing the boundary. Ordered darts
are transposed and the corners appearing in each vertex link run
backwards. Thus the Euler count and link connectivity are unchanged.
The graph with all boundary edges included is identical.
-/

namespace GNRS.Disc
open SimpleGraph Set List Relation

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {F : Set (List V)}
  {x y z : V} {L M : List V}

private theorem unrev (h : Next L.reverse x y) : Next L y x := by
  simpa only [List.reverse_reverse] using h.reverse

theorem reverse_uses : Uses (List.reverse '' F) x y ↔ Uses F y x := by
  constructor
  · rintro ⟨_,⟨P,m,rfl⟩,e⟩
    exact ⟨P,m,unrev e⟩
  rintro ⟨P,m,e⟩
  exact ⟨P.reverse,Set.mem_image_of_mem _ m,e.reverse⟩

theorem Joins.reflect (h : Joins F x y z) : Joins (List.reverse '' F) x y z := by
  induction h with
  | rel a b h =>
    obtain ⟨P,m,e,g⟩ := h
    exact .symm _ _ (.rel _ _ ⟨P.reverse,Set.mem_image_of_mem _ m,g.reverse,e.reverse⟩)
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ik => exact .trans _ _ _ ih ik

theorem Faces.reflect (h : Faces F) : Faces (List.reverse '' F) := by
  refine ⟨h.finite.image _,?_,?_,?_,?_⟩
  · rintro _ ⟨L,m,rfl⟩
    exact List.nodup_reverse.mpr (h.simple _ m)
  · rintro _ ⟨L,m,rfl⟩
    simpa using h.size _ m
  · rintro a b _ _ ⟨P,p,rfl⟩ ⟨Q,q,rfl⟩ e g
    exact congrArg List.reverse (h.unique p q (unrev e) (unrev g))
  intro a b c u v
  simp only [reverse_uses] at u v
  exact (h.vertex u.symm v.symm).reflect

theorem Patch.reflect (h : Patch G S L F) : Patch G S L.reverse (List.reverse '' F) := by
  refine ⟨h.toFaces.reflect,List.nodup_reverse.mpr h.nd,by simpa using h.long,
    by rw [nodes_reverse]; exact h.inside,by rw [nodes_reverse]; exact h.access,?_,?_⟩
  · intro a b
    rw [reverse_uses,h.uses,Arrow,Arrow]
    have rev {a b : V} : Next L.reverse a b ↔ Next L b a := ⟨unrev,Next.reverse⟩
    rw [rev,rev,G.adj_comm]
    tauto
  have dirs : darts (List.reverse '' F) = Prod.swap '' darts F := by
    ext ⟨a,b⟩
    change Uses (List.reverse '' F) a b ↔ _
    rw [reverse_uses]
    constructor
    · exact fun m => ⟨(b,a),m,rfl⟩
    rintro ⟨⟨u,v⟩,m,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact m
  rw [dirs,Set.ncard_image_of_injective _ (Function.LeftInverse.injective
      (show Function.LeftInverse (@Prod.swap V V) Prod.swap from fun _ => rfl)),
    Set.ncard_image_of_injective _ List.reverse_injective,List.length_reverse]
  exact h.euler

theorem Patch.reorder (h : Patch G S L F) (same : Depth.Surface.Same L M) :
    ∃ K, Patch G S M K := by
  rcases same with t|t
  · exact ⟨_,h.rotate t⟩
  exact ⟨_,h.reflect.rotate t⟩

#print axioms reverse_uses
#print axioms Joins.reflect
#print axioms Faces.reflect
#print axioms Patch.reflect
#print axioms Patch.reorder

end GNRS.Disc

namespace GNRS.Tiles
open SimpleGraph Set Disc List

theorem tile_same {V : Type*} (G : SimpleGraph V) (S : Set V) {L M : List V}
    (same : Depth.Surface.Same L M) : tile G S L = tile G S M := by
  ext x y
  exact or_congr Iff.rfl (and_congr Iff.rfl ⟨same.side,same.symm.side⟩)

#print axioms tile_same
end GNRS.Tiles
