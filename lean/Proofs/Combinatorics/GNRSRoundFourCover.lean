import Proofs.Combinatorics.GNRSRoundFour

/-!
# Exact edge and vertex coverage by four sectors

At a shared seam the two directions of a dart are allocated
separately. Passing to simple graphs only after this allocation
prevents extra chords of a seam from being lost or duplicated.
-/
noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W : List V} {A B S T : Set V}

namespace Sheet
variable (C : Sheet D S L) (H : Sheet D S O) (E : Sheet D S M) (F : Sheet D S N)

variable {I J : List V} (P₀ : Sheet D S I) (Q₀ : Sheet D S J)

private lemma count_four {c h e f p q : ℤ} (law : c = ((e+f)+(p+q))+h)
    (u : c = 0 ∨ c = 2) (v : h = 0 ∨ h = 2)
    (r : e = 0 ∨ e = 2) (s : f = 0 ∨ f = 2)
    (l : p = 0 ∨ p = 2) (t : q = 0 ∨ q = 2) :
    c = 2 ∧ h ≠ 2 ↔ ((e = 2 ∨ f = 2) ∨ (p = 2 ∨ q = 2)) := by omega

lemma where_adj (e : G.Adj x y) (u : x ∈ S) (v : y ∈ S) :
    (x,y) ∈ C.arrows ↔ C.count x y = 2 :=
  ⟨fun h => (C.arrow_iff.mp h).2.2.2,fun h => C.arrow_iff.mpr ⟨e,u,v,h⟩⟩

variable {C H E F P₀ Q₀}

/-- Read back the vertices of any two-sector split. -/
lemma vertices_zone (s : C.Split H E F) (sep : Disjoint (nodes L) (nodes O)) :
    x ∈ C.zone H ↔ ∃ y, (x,y) ∈ C.arrows \ H.arrows := by
  rw [← s.union sep,Set.mem_union,E.vertices,F.vertices,s.difference]
  exact ⟨fun m => m.elim (fun ⟨y,h⟩ => ⟨y,.inl h⟩) (fun ⟨y,h⟩ => ⟨y,.inr h⟩),
    fun ⟨y,h⟩ => h.imp (fun p => ⟨y,p⟩) (fun p => ⟨y,p⟩)⟩

namespace Four
variable (w : C.Four H E F P₀ Q₀)
include w

lemma difference : C.arrows \ H.arrows = (E.arrows ∪ F.arrows) ∪ (P₀.arrows ∪ Q₀.arrows) := by
  ext ⟨x,y⟩
  simp only [Set.mem_sdiff,Set.mem_union]
  by_cases a : G.Adj x y ∧ x ∈ S ∧ y ∈ S
  · obtain ⟨e,u,v⟩ := a
    rw [C.where_adj e u v,H.where_adj e u v,E.where_adj e u v,
      F.where_adj e u v,P₀.where_adj e u v,Q₀.where_adj e u v]
    exact count_four (w u v e) (C.dichotomy u e) (H.dichotomy u e)
      (E.dichotomy u e) (F.dichotomy u e) (P₀.dichotomy u e) (Q₀.dichotomy u e)
  have off {B : List V} (T : Sheet D S B) : (x,y) ∉ T.arrows :=
    fun m => let k := T.arrow_iff.mp m; a ⟨k.1,k.2.1,k.2.2.1⟩
  simp only [off, false_and, or_self]

lemma tiles :
    (Tiles.tile E.graph E.face M ⊔ Tiles.tile F.graph F.face N) ⊔
      (Tiles.tile P₀.graph P₀.face I ⊔ Tiles.tile Q₀.graph Q₀.face J) = C.strip H := by
  ext x y
  simp only [SimpleGraph.sup_adj,E.tile_iff,F.tile_iff,P₀.tile_iff,Q₀.tile_iff]
  change _ ↔ (x,y) ∈ C.arrows \ H.arrows ∨ (y,x) ∈ C.arrows \ H.arrows
  simp only [w.difference,Set.mem_union]
  tauto

lemma union {L' O' : List V} {A : Sheet D S L'} {B : Sheet D S O'}
    (s : C.Split H A B) (sep : Disjoint (nodes L) (nodes O)) :
    (E.face ∪ F.face) ∪ (P₀.face ∪ Q₀.face) = C.zone H := by
  ext x
  simp only [Set.mem_union,vertices_zone s sep,w.difference,E.vertices,F.vertices,
    P₀.vertices,Q₀.vertices,exists_or]
  rfl

#print axioms difference
#print axioms tiles
#print axioms union

end Four
end Sheet
end GNRS.Round
